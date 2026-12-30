module

public import Rates.Slice
public import Rates.Dim

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

theorem dimR_image_mod {V W : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (H : Submodule ℝ W) (f : V →ₗ[ℝ] W) :
    dimR (H ⊔ f.range) + dimR (H.comap f) = dimR H + finrank ℝ V := by
  have h := dim_quot_map_sup f.range H
  rw [sup_comm,← LinearMap.range_comp] at h
  have h' := (H.mkQ.comp f).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at h'
  unfold dimR
  exact_mod_cast (show finrank ℝ ↥(H ⊔ f.range) + finrank ℝ (H.comap f) =
    finrank ℝ H + finrank ℝ V by omega)

namespace Model
variable (M : Model)

/-- Width ℓ of the projected pencil after all pair cancellations. -/
def ell : ℝ := M.rd M.Nplus - M.rd M.H

/-- The contribution e at a projective direction. -/
def eDir (ξ : Dir) : ℝ := M.rd (M.H ⊔ M.E ξ) - M.rd M.H

def tOf (m : ℝ) : ℝ := (M.ell + M.cDim + M.fDim) / 2 - m

theorem ell_nonneg : 0 ≤ M.ell := sub_nonneg.mpr (M.rd_mono M.H_le_Nplus)

theorem eDir_nonneg (ξ : Dir) : 0 ≤ M.eDir ξ :=
  sub_nonneg.mpr (M.rd_mono le_sup_left)

theorem eDir_le (ξ : Dir) : M.eDir ξ ≤ M.ell :=
  sub_le_sub (M.rd_mono (sup_le M.H_le_Nplus (M.E_le ξ))) le_rfl

theorem sup_E_H (ξ ζ : Dir) (h : ξ ≠ ζ) :
    (M.H ⊔ M.E ξ) ⊔ (M.H ⊔ M.E ζ) = M.Nplus := by
  rw [sup_sup_sup_comm,sup_idem,M.E_sup h,sup_eq_right.mpr M.H_le_Nplus]

theorem ell_le_add {a b : Dir} (h : a ≠ b) : M.ell ≤ M.eDir a + M.eDir b := by
  have he := M.rd_submod (M.H ⊔ M.E a) (M.H ⊔ M.E b)
  rw [M.sup_E_H a b h] at he
  have hl := M.rd_mono (le_inf (show M.H ≤ M.H ⊔ M.E a from le_sup_left)
    (show M.H ≤ M.H ⊔ M.E b from le_sup_left))
  unfold ell eDir
  linarith

theorem line_max (ξ : Dir) :
    dimR (M.H ⊔ M.E ξ) ≤ dimR (M.H ⊔ M.E (.axis 0)) ∧
    dimR (M.H ⊔ M.E ξ) ≤ dimR (M.H ⊔ M.E (.axis 1)) := by
  have aux (ζ : Dir) (hl : ∀ p, M.evalDir ζ p ∈ M.H → M.evalDir ξ p ∈ M.H) :
      dimR (M.H ⊔ M.E ξ) ≤ dimR (M.H ⊔ M.E ζ) := by
    have h : M.H.comap (M.evalDir ζ) ≤ M.H.comap (M.evalDir ξ) := fun p hp => hl p hp
    unfold E
    linarith [dimR_image_mod M.H (M.evalDir ζ),dimR_image_mod M.H (M.evalDir ξ),dimR_mono h]
  constructor
  · apply aux
    intro p hp
    have hl : p.val.1 ∈ M.H := by simpa [M.evalDir_apply] using hp
    exact M.H.add_mem (M.H.smul_mem _ hl) (M.H.smul_mem _ (M.kernel_axis p hl))
  · apply aux
    intro p hp
    have hl : p.val.2 ∈ M.H := by simpa [M.evalDir_apply] using hp
    exact M.H.add_mem (M.H.smul_mem _ (M.kernel_axis' p hl)) (M.H.smul_mem _ hl)

theorem line_half (ξ : Dir) :
    2 * dimR (M.H ⊔ M.E ξ) = dimR M.Nplus + dimR M.H := by
  let A := M.H ⊔ M.E (.axis 0)
  let B := M.H ⊔ M.E (.axis 1)
  have hint : A ⊓ B = M.H := by
    refine le_antisymm ?_ (le_inf le_sup_left le_sup_left)
    rw [← M.inf_sup_H Order3.base] -- restrict to the two incident sums
    have ha : A ≤ M.U 0 ⊔ M.H := by
      unfold A
      rw [M.E_axis,sup_comm]
      exact sup_le_sup_right inf_le_left _
    have hb : B ≤ M.U 1 ⊔ M.H := by
      unfold B
      rw [M.E_axis,sup_comm]
      exact sup_le_sup_right inf_le_left _
    exact inf_le_inf ha hb
  have hsum : A ⊔ B = M.Nplus := M.sup_E_H _ _ (by simp)
  have he := dimR_law A B
  rw [hsum,hint] at he
  have hA : dimR (M.H ⊔ M.E ξ) ≤ dimR A := (M.line_max ξ).1
  have hB : dimR (M.H ⊔ M.E ξ) ≤ dimR B := (M.line_max ξ).2
  have hab : dimR A = dimR B := le_antisymm (M.line_max _).2 (M.line_max _).1
  by_cases hz : ξ = Dir.axis 0
  · subst ξ
    change 2*dimR A = _
    linarith
  have hl := dimR_law (M.H ⊔ M.E ξ) (M.H ⊔ M.E (.axis 0))
  rw [M.sup_E_H _ _ hz] at hl
  have hm : dimR M.H ≤ dimR ((M.H ⊔ M.E ξ) ⊓ A) :=
    dimR_mono (le_inf le_sup_left le_sup_left)
  change dimR M.Nplus + dimR ((M.H ⊔ M.E ξ) ⊓ A) = _ + dimR A at hl
  linarith

theorem c_rank : (M.cDim : ℝ) = dimR M.Nplus - M.rd M.Nplus := by
  change dimR M.C = _
  rw [M.C_pull,M.dimR_pull]

theorem f_rank : (M.fDim : ℝ) = dimR M.H - M.rd M.H := by
  change dimR M.J = _
  rw [M.J_pull,M.dimR_pull]

theorem tau_rank : (M.τ : ℝ) = dimR M.C₀ - M.rd M.C₀ := by
  change dimR M.P₀ = _
  rw [M.P₀_pull,M.dimR_pull]

theorem mu_rank (ξ : Dir) :
    (M.μAt ξ.fst ξ.snd : ℝ) = dimR (M.H ⊔ M.E ξ) - M.rd (M.H ⊔ M.E ξ) := by
  change dimR (M.C ⊓ M.Z ξ.fst ξ.snd) = _
  rw [M.slice_eq,M.dimR_pull]

/-- Lemma 4.1, identity (rankid), including all three coordinate points. -/
theorem pencil_rank (ξ : Dir) :
    M.ell - 2 * M.eDir ξ = 2 * (M.μAt ξ.fst ξ.snd : ℝ) - M.cDim - M.fDim := by
  rw [M.mu_rank,M.c_rank,M.f_rank]
  unfold ell eDir
  linarith [M.line_half ξ]

theorem tOf_half : M.tOf (((M.cDim:ℝ) + M.fDim)/2) = M.ell/2 := by unfold tOf;ring

theorem tOf_mu (ξ : Dir) : M.tOf (M.μAt ξ.fst ξ.snd) = M.eDir ξ := by
  unfold tOf
  linarith [M.pencil_rank ξ]

end Model

end ThreeSensors

end
