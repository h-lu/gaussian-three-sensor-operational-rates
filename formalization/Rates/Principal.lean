module

public import Rates.Strict

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


/-- Theorem 2.5 (th:rates), p. 7. The inner test, the full operational inclusions,
two realized minima, cost bounds, strict price gap and both boundary equalities. -/
theorem theorem_2_5 :
    ∀ M : Model, M.Valid →
      (M.inner ⊆ M.full M.AlmostSure ∧
       M.full M.AlmostSure ⊆ M.full M.MSE ∧
       M.full M.MSE ⊆ M.sequential M.MSE ∧ M.sequential M.MSE ⊆ M.outer ∧
       M.full M.AlmostSure ⊆ M.sequential M.AlmostSure ∧
       M.sequential M.AlmostSure ⊆ M.sequential M.MSE ∧
       M.inner ⊆ M.full M.Uniform ∧ M.inner = M.program) ∧
      (∀ p : Triple, 0 ≤ p → ∀ perm, Model.decreasing p perm →
        IsLeast (cost p '' M.outer) (M.price M.mOut p perm) ∧
        IsLeast (cost p '' M.inner) (M.price M.mIn p perm) ∧ M.costBounds p perm) ∧
      ((¬ ∃ q, M.Exception q) → M.allEqual M.outer) ∧
      ((∃ q, M.Exception q) →
        M.full M.MSE ⊂ M.outer ∧ M.sequential M.MSE ⊂ M.outer ∧
        M.full M.AlmostSure ⊂ M.outer ∧ M.sequential M.AlmostSure ⊂ M.outer ∧
        ∀ p : Triple, 0 ≤ p → 0 < Model.alpha p → ∀ perm, Model.decreasing p perm →
          ENNReal.ofReal (M.price M.mOut p perm) < M.lowerCost p) ∧
      M.boundaryExact M.outer ∧ M.boundaryExact M.cuts := by
  intro M hm
  refine ⟨hm.sandwich,fun _ hp _ h => ⟨hm.outer_price hp h,hm.inner_price hp h,hm.bounds hp h⟩,
    hm.allEqual_of_no_exception,?_,hm.faces Set.Subset.rfl,hm.faces M.outer_cuts⟩
  rintro ⟨q,h⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm.proper_subsets h
  exact ⟨h₁,h₂,h₃,h₄,hm.strict_price h⟩


end ThreeSensors

end
