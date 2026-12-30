module

public import Rates.PrivateRank

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

variable (σ : Equiv.Perm Sensor)


theorem cycle_section :
    ∃ B : Coords (M.mStar σ) →ₗ[ℝ] Vec M.s,
      (∀ x, B x ∈ M.altFiber σ) ∧
      (∀ x, B x ∈ M.halfDifference σ → x = 0) ∧
      finrank ℝ ↥((off (M.privateSpan σ)).comp B).ker = M.mStar σ - M.jStar σ := by
  let L := M.halfDifference σ
  let W := M.privateSpan σ
  let A := M.altFiber σ
  obtain ⟨T,hT,ht⟩ := relative_complement (show L ≤ A from M.half_le σ)
  have he : finrank ℝ T = M.mStar σ := by
    have hd := dim_quot_map A L
    rw [inf_eq_right.mpr (M.half_le σ)] at hd
    change finrank ℝ (A.map L.mkQ) + finrank ℝ L = finrank ℝ A at hd
    have hh := dim_add_of_disjoint hT
    rw [ht] at hh
    change _ = finrank ℝ (A.map L.mkQ)
    omega
  let e : Coords (M.mStar σ) ≃ₗ[ℝ] T := LinearEquiv.ofFinrankEq _ _ ((finrank_coords _).trans he.symm)
  let B := T.subtype.comp e.toLinearMap
  have hi : Function.Injective B := Subtype.val_injective.comp e.injective
  have hr : B.range = T := by
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  have hy (x) : B x ∈ T := (e x).property
  refine ⟨B,fun x => (show T ≤ A from ht ▸ le_sup_right) (hy x),fun x hx => ?_,?_⟩
  · exact hi (by rw [map_zero];exact (Submodule.disjoint_def.mp hT) _ hx (hy x))
  have heq : T.map W.mkQ = A.map W.mkQ := by
    have hb : L.map W.mkQ = ⊥ := bot_unique (Submodule.map_le_iff_le_comap.mpr
      (by rw [Submodule.comap_bot,Submodule.ker_mkQ]; exact M.half_span σ))
    rw [← ht,Submodule.map_sup,hb,bot_sup_eq]
  have hd := (W.mkQ.comp B).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,hr,heq,finrank_coords] at hd
  have hker : ((off W).comp B).ker = (W.mkQ.comp B).ker := by
    rw [LinearMap.ker_comp,ker_off,LinearMap.ker_comp,Submodule.ker_mkQ]
  rw [hker]
  change _ = M.mStar σ - finrank ℝ (A.map W.mkQ)
  omega

theorem piece_section (i : Sensor) :
    ∃ p : Coords (M.mulDim σ i) →ₗ[ℝ] M.X,
      (∀ j, j ≠ i → ∀ x, M.reading (σ j) (p x) = 0) ∧
      (∀ x, M.F (p x) ∈ M.piece σ i) ∧ Function.Injective (M.F.comp p) := by
  let T := M.piece σ i
  let e := coordEquiv T
  let g := T.subtype.comp e.toLinearMap
  obtain ⟨k,hk,hk'⟩ := lift_on M.F (M.variations {σ i})
  have h (x) : M.F (k (g x)) = g x := hk' _ (M.piece_le σ i (e x).property)
  refine ⟨k.comp g,fun j hj x => (M.mem_var_read _ _).mp (hk _) _ (by simp [hj]),?_,?_⟩
  · intro x
    rw [LinearMap.comp_apply,h]
    exact (e x).property
  intro x y hxy
  change M.F (k (g x)) = M.F (k (g y)) at hxy
  rw [h,h] at hxy
  exact e.injective (Subtype.ext hxy)

end ThreeSensors.Model

end
