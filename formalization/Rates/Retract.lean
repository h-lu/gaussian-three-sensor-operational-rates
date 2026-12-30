module

public import Rates.CycleFactor

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor

variable {M : Model} {q : ℚ} {r : ℕ} (C : M.CycleFactor q r)


def signal := C.proj.comp M.F

theorem resolve :
    ∃ p : M.X →ₗ[ℝ] Coords r,
      (∀ x ∈ (M.reading 0).ker, p x = ((q:ℝ)-1) • C.signal x) ∧
      (∀ y ∈ (M.reading 1).ker, p y = 0) ∧
      ∀ z ∈ (M.reading 2).ker, p z = (q:ℝ) • C.signal z := by
  let P : Submodule ℝ (M.X × M.X × M.X) :=
    (M.reading 0).ker.prod ((M.reading 1).ker.prod (M.reading 2).ker)
  let f := LinearMap.id (R:=ℝ) (M:=M.X)
  let F : M.X × M.X × M.X →ₗ[ℝ] M.X := f.coprod (f.coprod f)
  let G : M.X × M.X × M.X →ₗ[ℝ] Coords r :=
    (((q:ℝ)-1) • C.signal).coprod ((0 : M.X →ₗ[ℝ] Coords r).coprod ((q:ℝ) • C.signal))
  have hh : ∀ t ∈ P, F t = 0 → G t = 0 := by
    rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩ he
    change x+(y+z) = 0 at he
    change M.reading 2 z = 0 at hz
    have h : M.reading 2 (-y) = M.reading 2 x := by
      rw [eq_neg_of_add_eq_zero_left he,map_neg,map_neg,map_add,hz,add_zero]
    have h₁ : C.signal x = (q:ℝ) • C.signal (-y) := C.maps_read (neg_mem hy) hx h
    rw [map_neg] at h₁
    have h₂ := congrArg C.signal he
    rw [map_add,map_add,map_zero] at h₂
    have h₃ : C.signal z = -(C.signal x + C.signal y) :=
      eq_neg_of_add_eq_zero_right (by rwa [add_assoc])
    change ((q:ℝ)-1) • C.signal x + (0 + (q:ℝ) • C.signal z) = 0
    rw [h₃,h₁]
    module
  obtain ⟨p,_,hp⟩ := factor_on (U:=⊤) hh (fun _ _ => trivial)
  refine ⟨p,?_,?_,?_⟩
  · intro x hx
    have h := hp (x,0,0) ⟨hx,zero_mem _,zero_mem _⟩
    simpa [F,G,f] using h
  · intro y hy
    have h := hp (0,y,0) ⟨zero_mem _,hy,zero_mem _⟩
    simpa [F,G,f] using h
  intro z hz
  have h := hp (0,0,z) ⟨zero_mem _,zero_mem _,hz⟩
  simpa [F,G,f] using h

theorem extract (h : M.Exception q) :
    ∃ a b : M.X →ₗ[ℝ] Coords r, (M.reading 0).ker ≤ a.ker ∧
      (M.reading 1).ker ≤ b.ker ∧ (M.reading 2).ker ≤ (a+b).ker ∧
      ∀ x, C.signal x = a x + (q:ℝ) • b x := by
  obtain ⟨p,hx,hy,hz⟩ := C.resolve
  let b := (((q:ℝ)-1)⁻¹ * (q:ℝ)⁻¹) • p
  have h₀ := h.nonzero
  have h₁ := sub_ne_zero.mpr h.nonunit
  refine ⟨C.signal - (q:ℝ) • b,b,?_,?_,?_,?_⟩
  · intro x hh
    change C.signal x - (q:ℝ) • b x = 0
    rw [show b x = _ from LinearMap.smul_apply _ _ x,hx _ hh,smul_smul,smul_smul,mul_assoc _ (((q:ℝ)-1)⁻¹*(q:ℝ)⁻¹),
      show (q:ℝ) * (((q:ℝ)-1)⁻¹ * (q:ℝ)⁻¹ * ((q:ℝ)-1)) = 1 by field_simp,one_smul,sub_self]
  · intro x hh
    rw [LinearMap.mem_ker]
    simp [b,hy _ hh]
  · intro x hh
    change C.signal x - (q:ℝ) • b x + b x = 0
    have hb : ((q:ℝ)-1) • b x = C.signal x := by
      rw [show b x = _ from LinearMap.smul_apply _ _ x,hz _ hh,smul_smul,smul_smul,mul_assoc _ (((q:ℝ)-1)⁻¹*(q:ℝ)⁻¹),
        show ((q:ℝ)-1)*(((q:ℝ)-1)⁻¹*(q:ℝ)⁻¹*(q:ℝ)) = 1 by field_simp,one_smul]
    rw [sub_smul,one_smul] at hb
    rw [← hb]
    abel
  intro x
  simp

theorem localize {i : Sensor} {a : M.X →ₗ[ℝ] Coords r} (ha : (M.reading i).ker ≤ a.ker) :
    ∃ f : Vec (M.m i) →ₗ[ℝ] Coords r, ∀ x, f (M.reading i x) = a x := by
  obtain ⟨f,_,he⟩ := factor_on (P:=⊤) (U:=⊤) (f:=M.reading i) (g:=a)
    (fun _ _ h => ha h) (fun _ _ => trivial)
  exact ⟨f,fun x => he x trivial⟩

theorem local_read (h : M.Exception q) :
    ∃ f : ∀ i, Vec (M.m i) →ₗ[ℝ] Coords r,
      (∀ x, f 0 (M.reading 0 x) + f 1 (M.reading 1 x) = f 2 (M.reading 2 x)) ∧
      ∀ x, C.proj (M.F x) = f 0 (M.reading 0 x) + (q:ℝ) • f 1 (M.reading 1 x) := by
  obtain ⟨a,b,ha,hb,hc,he⟩ := C.extract h
  obtain ⟨u,hu⟩ := localize ha
  obtain ⟨v,hv⟩ := localize hb
  obtain ⟨w,hw⟩ := localize hc
  let f : ∀ i, Vec (M.m i) →ₗ[ℝ] Coords r := Fin.cons u (Fin.cons v (Fin.cons w (fun i => Fin.elim0 i)))
  refine ⟨f,fun x => ?_,fun x => ?_⟩
  · change u _ + v _ = w _
    rw [hu,hv,hw];rfl
  change C.proj (M.F x) = u _ + (q:ℝ) • v _
  rw [hu,hv]
  exact he x

end ThreeSensors.Model.CycleFactor

end
