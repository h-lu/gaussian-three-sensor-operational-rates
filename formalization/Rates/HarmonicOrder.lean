module

public import Rates.Nonharmonic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


variable (σ : Equiv.Perm Sensor)
abbrev altFiber := M.orderZ σ 1 (-1)

theorem alt_mem (z : Vec M.s) :
    z ∈ M.altFiber σ ↔ ∃ x y : M.X, M.reading (σ 1) x = 0 ∧ M.reading (σ 0) y = 0 ∧
      M.reading (σ 2) x = M.reading (σ 2) y ∧ M.F x = z ∧ M.F y = -z := by
  rw [altFiber,M.mem_orderZ,one_smul,neg_one_smul,M.mem_K]

theorem lift_fiber (z : Vec M.s) (t : ℝ) :
    z ∈ M.Z 1 t ↔ ∃ x y : M.X, M.reading 1 x = 0 ∧ M.reading 0 y = 0 ∧
      M.reading 2 x = M.reading 2 y ∧ M.F x = z ∧ M.F y = t • z := by
  rw [M.mem_Z_one,M.mem_K]
  rfl

theorem harmonic_fiber {q : ℚ} (hq : harmonic q) :
    M.altFiber (harmonicOrder q) = M.Z 1 q := by
  rcases hq with rfl | rfl | rfl
  · rw [show harmonicOrder (-1) = 1 by norm_num [harmonicOrder],Rat.cast_neg,Rat.cast_one]
    rfl
  · have e₀ : harmonicOrder (1/2) 0 = 2 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
    have e₁ : harmonicOrder (1/2) 1 = 0 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
    have e₂ : harmonicOrder (1/2) 2 = 1 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
    ext z
    rw [alt_mem,e₀,e₁,e₂,lift_fiber,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    constructor
    · rintro ⟨x,y,hx,hy,hxy,hf,hg⟩
      refine ⟨(1/2:ℝ) • (x-y),(1/2:ℝ) • x,?_,?_,?_,?_,?_⟩
      · rw [map_smul,map_sub,hxy,sub_self,smul_zero]
      · rw [map_smul,hx,smul_zero]
      · rw [map_smul,map_smul,map_sub,hy,sub_zero]
      · rw [map_smul,map_sub,hf,hg];module
      rw [map_smul,hf]
    rintro ⟨x,y,hx,hy,hxy,hf,hg⟩
    refine ⟨(2:ℝ) • y,(2:ℝ) • (y-x),?_,?_,?_,?_,?_⟩
    · rw [map_smul,hy,smul_zero]
    · rw [map_smul,map_sub,hxy,sub_self,smul_zero]
    · rw [map_smul,map_smul,map_sub,hx,sub_zero]
    · rw [map_smul,hg];module
    rw [map_smul,map_sub,hf,hg];module
  have e₀ : harmonicOrder 2 0 = 2 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
  have e₁ : harmonicOrder 2 1 = 1 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
  have e₂ : harmonicOrder 2 2 = 0 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
  ext z
  rw [alt_mem,e₀,e₁,e₂,lift_fiber,Rat.cast_ofNat]
  constructor
  · rintro ⟨x,y,hx,hy,hxy,hf,hg⟩
    refine ⟨x,x-y,hx,?_,?_,hf,?_⟩
    · rw [map_sub,hxy,sub_self]
    · rw [map_sub,hy,sub_zero]
    rw [map_sub,hf,hg];module
  rintro ⟨x,y,hx,hy,hxy,hf,hg⟩
  refine ⟨x,x-y,hx,?_,?_,hf,?_⟩
  · rw [map_sub,hxy,sub_self]
  · rw [map_sub,hy,sub_zero]
  rw [map_sub,hf,hg];module

theorem lift_alt {d : ℕ} (B : Coords d →ₗ[ℝ] Vec M.s)
    (h : ∀ x, B x ∈ M.altFiber σ) :
    ∃ L R : Coords d →ₗ[ℝ] M.X, (∀ x, M.reading (σ 1) (L x) = 0) ∧
      (∀ x, M.reading (σ 0) (R x) = 0) ∧
      (∀ x, M.reading (σ 2) (L x) = M.reading (σ 2) (R x)) ∧
      (∀ x, M.F (L x) = B x) ∧ ∀ x, M.F (R x) = -B x := by
  let P := ((M.reading (σ 1)).ker.prod (M.reading (σ 0)).ker) ⊓
    ((M.reading (σ 2)).comp (LinearMap.fst ℝ M.X M.X - LinearMap.snd ℝ M.X M.X)).ker
  let f := M.F.prodMap M.F
  let g := B.prod (-B)
  have hg (a) : g a ∈ P.map f := by
    obtain ⟨x,y,hx,hy,hz,hu,hv⟩ := (M.alt_mem σ _).mp (h a)
    exact ⟨(x,y),⟨⟨hx,hy⟩,by change M.reading _ (x-y) = 0;rw [map_sub,sub_eq_zero];exact hz⟩,Prod.ext hu hv⟩
  obtain ⟨k,hk,hk'⟩ := lift_on f P
  let p := k.comp g
  have hp (a) : p a ∈ P := hk _
  have hf (a) : f (p a) = g a := hk' _ (hg a)
  refine ⟨(LinearMap.fst ℝ _ _).comp p,(LinearMap.snd ℝ _ _).comp p,
    fun a => (hp a).1.1,fun a => (hp a).1.2,?_,fun a => congrArg Prod.fst (hf a),
    fun a => congrArg Prod.snd (hf a)⟩
  intro a
  have h : M.reading (σ 2) ((p a).1 - (p a).2) = 0 := (hp a).2
  rw [map_sub,sub_eq_zero] at h
  exact h

end ThreeSensors.Model

end
