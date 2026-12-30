module

public import Rates.Attain
public import Rates.ChartGeneric
public import Rates.Sandwich

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

open MeasureTheory
/-- Theorem 3.7 (th:fixedreadings), p. 12. Exact range, prescribed rational slope,
countable smooth cover with quantitative codimension and chartwise almost-everywhere
equality for every representative of the row space. -/
theorem theorem_3_7 :
    ∀ O : Observations, O.Valid → ∀ k : ℕ, k ≤ O.n →
      let upper := min O.cycles (min k (O.n - k))
      O.gaps k = (fun h : ℕ => (h : ℝ)) '' Set.Iic upper ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ upper → ∀ q : ℚ, q ≠ 0 → q ≠ 1 →
        ∃ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F ∧
          (O.model F).gap = h ∧ (O.model F).Exception q) ∧
      (∀ h₀ : ℕ, 1 ≤ h₀ →
        ∃ family : Set (Set (Submodule ℝ (Dual ℝ O.X))), family.Countable ∧
          (∀ S ∈ family, ∃ c : ℕ, h₀ * (h₀ + Nat.dist (O.n - k) O.g) ≤ c ∧
            O.SmoothStratum k c S) ∧
          ∀ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F →
            (h₀ : ℝ) ≤ (O.model F).gap → O.row F ∈ ⋃₀ family) ∧
      ∀ e : O.Splitting k, ∀ᵐ x ∂(volume : Measure (ChartCoords k (O.n - k))),
        ∀ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F → O.row F = O.plane k e x →
          (O.model F).allEqual (O.model F).outer := by
  intro O ho k hk
  exact ⟨O.gaps_eq hk,O.gaps_prescribed hk,O.smooth_cover hk,
    fun e => (O.ae_no_exception e).mono fun _ hx F hf hr =>
      (O.model_valid F ho hf).allEqual_of_no_exception (hx F hf hr)⟩

end ThreeSensors

end
