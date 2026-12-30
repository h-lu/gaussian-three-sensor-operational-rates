module

public import Rates.SelectDecode

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


open MeasureTheory Filter Asymptotics
variable {M : Model} {a : Triple} {d : ℕ} {H K : ℝ}

/-- A fixed spacing of exponents costs only a bounded amount at real precisions. -/
theorem mse_spacing (hm : M.Valid) (ha : 0 ≤ a) (hd : 0 < d)
    (h : ∀ᶠ t : ℕ in atTop, ∃ (L : M.Codes) (bad : M.X → Prop) (b : ℕ),
      M.Budget L (linearBudget a (↑(d*t):ℝ) H) ∧ M.RiskControl L bad (d*t) b K) :
    a ∈ M.full M.MSE := by
  let := hm.prob
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt (24*K^2) (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let A : ℝ := g + (d:ℝ) * (1 + N)
  refine ⟨ha,fun i _ => a i*A + H,fun i => isLittleO_const_id_atTop _,?_⟩
  filter_upwards [eventually_ge_atTop 0] with z hz
  let t := ⌈(z+g)/d⌉₊ + N
  have hd' : (0:ℝ) < d := by positivity
  have ht₁ : z+g ≤ (↑(d*t):ℝ) := by
    rw [Nat.cast_mul,mul_comm,← div_le_iff₀ hd']
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have ht₂ : (↑(d*t):ℝ) ≤ z + A := by
    have hh := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show (0:ℝ) ≤ (z+g)/d by positivity)).le hd'.le
    rw [add_mul,div_mul_cancel₀ _ hd'.ne'] at hh
    unfold A t
    push_cast
    linarith
  obtain ⟨L,bad,b,hL,hr⟩ := hN t (Nat.le_add_left _ _)
  refine ⟨M.prefer L bad,hL.1,hr.mse hg.le ht₁,fun i => (hL.2 i).trans ?_⟩
  change a i * (↑(d*t):ℝ) + H ≤ a i * z + (a i*A + H)
  linarith only [mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ a i from ha i)]

end ThreeSensors.Model

end
