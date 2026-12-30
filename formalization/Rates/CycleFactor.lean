module

public import Rates.Principal
public import Rates.SplitRank

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


/-- A split restriction, including the left inverse on the actual target. -/
structure CycleFactor (M : Model) (q : ℚ) (r : ℕ) where
  embed : Coords r →ₗ[ℝ] Vec M.s
  proj : Vec M.s →ₗ[ℝ] Coords r
  retract : ∀ a, proj (embed a) = a
  inside : ∀ a, embed a ∈ M.Z 1 q
  kill : ∀ x ∈ M.differenceSpace q, proj x = 0

variable {M} {q : ℚ} {r : ℕ}

theorem factor_exists (hr : r ≤ M.splitRank q) : Nonempty (M.CycleFactor q r) := by
  rw [M.splitRank_eq] at hr
  let A := M.Z 1 q
  let d := (M.differenceSpace q).mkQ
  let W := A.map d
  obtain ⟨e,he⟩ := (finrank_le_iff_exists_linearMap (R:=ℝ)
    (M:=Coords r) (M':=W)).mp (by rw [finrank_coords];exact hr)
  let f := W.subtype.comp e
  have hf : Function.Injective f := Subtype.val_injective.comp he
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨k,hk,hk'⟩ := lift_on d A
  refine ⟨k.comp f,g.comp d,?_,fun _ => hk _,?_⟩
  · intro a
    change g (d (k (f a))) = a
    rw [hk' (f a) (e a).property]
    exact DFunLike.congr_fun hg a
  intro x hx
  have he' : d x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [LinearMap.comp_apply,he',map_zero]

theorem Exception.one_le_split (h : M.Exception q) : 1 ≤ M.splitRank q := by
  have ht := h.2.2
  have hr := h.gap_le_split
  omega

namespace CycleFactor
variable (C : M.CycleFactor q r)
theorem maps {u v} (h : (u,v) ∈ M.K 1) : C.proj v = (q:ℝ) • C.proj u := by
  have hk := C.kill (v - (q:ℝ) • u) ⟨_,h,rfl⟩
  rwa [map_sub,map_smul,sub_eq_zero] at hk

theorem maps_read {x y : M.X} (hx : M.reading 1 x = 0) (hy : M.reading 0 y = 0)
    (he : M.reading 2 x = M.reading 2 y) :
    C.proj (M.F y) = (q:ℝ) • C.proj (M.F x) :=
  C.maps ((M.mem_K 1 _ _).mpr ⟨x,y,hx,hy,he,rfl,rfl⟩)

theorem embed_inj : Function.Injective C.embed := Function.LeftInverse.injective C.retract

theorem exists_lifts :
    ∃ L R : Coords r →ₗ[ℝ] M.X,
      (∀ a, M.reading 1 (L a) = 0) ∧ (∀ a, M.reading 0 (R a) = 0) ∧
      (∀ a, M.reading 2 (L a) = M.reading 2 (R a)) ∧
      (∀ a, M.F (L a) = C.embed a) ∧ ∀ a, M.F (R a) = (q:ℝ) • C.embed a := by
  let P := ((M.reading 1).ker.prod (M.reading 0).ker) ⊓
    ((M.reading 2).comp (LinearMap.fst ℝ M.X M.X - LinearMap.snd ℝ M.X M.X)).ker
  let f := M.F.prodMap M.F
  let g := C.embed.prod ((q:ℝ) • C.embed)
  have he (a) : g a ∈ P.map f := by
    obtain ⟨x,y,hx,hy,hz,hu,hv⟩ := (M.mem_K 1 _ _).mp ((M.mem_Z_one _ _).mp (C.inside a))
    exact ⟨(x,y),⟨⟨hx,hy⟩,by change M.reading 2 (x-y) = 0;rw [map_sub,sub_eq_zero];exact hz⟩,Prod.ext hu hv⟩
  obtain ⟨k,hk,hk'⟩ := lift_on f P
  let p := k.comp g
  have hp (a) : p a ∈ P := hk _
  have hf (a) : f (p a) = g a := hk' _ (he a)
  refine ⟨(LinearMap.fst ℝ _ _).comp p,(LinearMap.snd ℝ _ _).comp p,
    fun a => (hp a).1.1,fun a => (hp a).1.2,?_,fun a => congrArg Prod.fst (hf a),
    fun a => congrArg Prod.snd (hf a)⟩
  intro a
  have h : M.reading 2 ((p a).1 - (p a).2) = 0 := (hp a).2
  rw [map_sub,sub_eq_zero] at h
  exact h
end CycleFactor

end ThreeSensors.Model

end
