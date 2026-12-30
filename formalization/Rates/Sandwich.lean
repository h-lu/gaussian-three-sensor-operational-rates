module

public import Rates.Converse

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Valid

open MeasureTheory Filter Real ProbabilityTheory FD
open scoped ENNReal Topology
variable {M : Model} (hm : M.Valid)
include hm


theorem sandwich :
    M.inner ⊆ M.full M.AlmostSure ∧
    M.full M.AlmostSure ⊆ M.full M.MSE ∧
    M.full M.MSE ⊆ M.sequential M.MSE ∧ M.sequential M.MSE ⊆ M.outer ∧
    M.full M.AlmostSure ⊆ M.sequential M.AlmostSure ∧
    M.sequential M.AlmostSure ⊆ M.sequential M.MSE ∧
    M.inner ⊆ M.full M.Uniform ∧ M.inner = M.program := by
  let := hm.prob
  exact ⟨hm.inner_ae,M.full_ae_subset_mse,M.full_subset_sequential _,hm.sequential_outer,
    M.full_subset_sequential _,M.sequential_ae_subset_mse,hm.inner_uniform,hm.inner_eq_program⟩

theorem equal_all {P : Set Triple} (hp : P ⊆ M.inner) (hs : M.sequential M.MSE ⊆ P) :
    M.allEqual P := by
  let := hm.prob
  have h₁ := (M.full_subset_sequential M.MSE).trans hs
  have h₂ := hp.trans hm.inner_ae
  exact ⟨Set.Subset.antisymm h₁ (hp.trans hm.inner_mse),
    Set.Subset.antisymm hs (hp.trans (hm.inner_mse.trans (M.full_subset_sequential _))),
    Set.Subset.antisymm (M.full_ae_subset_mse.trans h₁) h₂,
    Set.Subset.antisymm (M.sequential_ae_subset_mse.trans hs)
      (h₂.trans (M.full_subset_sequential _))⟩

theorem allEqual_of_no_exception (hn : ¬ ∃ q, M.Exception q) : M.allEqual M.outer := by
  apply hm.equal_all _ hm.sequential_outer
  rw [inner,M.eq_of_no_exception hn]
  exact Set.Subset.rfl

end ThreeSensors.Model.Valid

end
