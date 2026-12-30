module

public import Rates.Principal
public import Rates.HarmonicPrice
public import Rates.HighTotal
public import Rates.Fixed

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

/-- Theorem 2.6 (th:threshold), p. 7. Only the uniform criterion is an equivalence.
The two MSE rank tests are separate sufficient conditions. -/
theorem theorem_2_6 :
    ∀ M : Model, M.Valid → ∀ q : ℚ, M.Exception q →
      ((M.full M.AlmostSure = M.inner ∧ M.sequential M.AlmostSure = M.inner) ↔ harmonic q) ∧
      (¬ harmonic q → M.beatsTotal q M.AlmostSure) ∧
      (harmonic q → M.chi q ≤ 8 →
        M.allEqual M.inner ∧
        ∀ p : Triple, 0 ≤ p → ∀ perm, Model.decreasing p perm → M.harmonicBounds p perm) ∧
      (harmonic q → 6000 ≤ M.splitRank q → M.beatsTotal q M.MSE) := by
  intro M hm q h
  exact ⟨hm.equivalence h,hm.nonharmonic h,hm.low h,hm.high h⟩

end ThreeSensors

end
