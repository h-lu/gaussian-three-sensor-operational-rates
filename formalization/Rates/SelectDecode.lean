module

public import Rates.DigitReports

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


open Projection MeasureTheory
open scoped Classical

/-- The good subset need not be determined by the messages. The decoder chooses
a good representative if one is available in its countable message class. -/
def best (L : M.Codes) (bad : M.X → Prop) (w : Sensor → Word) : M.X :=
  if h : ∃ x, M.report L x = w ∧ ¬ bad x then h.choose else M.representative L w

def prefer (L : M.Codes) (bad : M.X → Prop) : M.Policy where
  __ := M.policy L
  decode t := M.F (M.best L bad t.1)
  decode_measurable := (measurable_of_countable (M.F ∘ M.best L bad)).comp measurable_fst

theorem best_spec (L : M.Codes) (bad : M.X → Prop) (x : M.X) :
    let y := M.best L bad (M.report L x)
    M.report L y = M.report L x ∧ (¬ bad x → ¬ bad y) := by
  dsimp only [best]
  split
  next h => exact ⟨h.choose_spec.1,fun _ => h.choose_spec.2⟩
  next h => exact ⟨M.report_representative L x,fun hx => (h ⟨x,rfl,hx⟩).elim⟩

structure RiskControl (L : M.Codes) (bad : M.X → Prop) (n b : ℕ) (K : ℝ) : Prop where
  meas : Measurable (fun ω : M.Trial => flag (bad ω.1))
  rare : (∫ ω, flag (bad ω.1) ∂M.law) ≤ 23 / (2:ℝ)^(2*b)
  diameter : ∀ x y, M.report L x = M.report L y →
    (2:ℝ)^n * ‖M.F x - M.F y‖ ≤ K*2^b ∧
    (¬ bad x → ¬ bad y → (2:ℝ)^n * ‖M.F x - M.F y‖ ≤ K)

namespace RiskControl
variable {M} {L : M.Codes} {bad : M.X → Prop} {n b : ℕ} {K : ℝ}
  (h : M.RiskControl L bad n b K)
include h

theorem pair (ω : M.Trial) :
    (2:ℝ)^n * M.error (M.prefer L bad) ω ≤ K*2^b ∧
    (¬ bad ω.1 → (2:ℝ)^n * M.error (M.prefer L bad) ω ≤ K) := by
  obtain ⟨he,hh⟩ := M.best_spec L bad ω.1
  obtain ⟨ha,hb⟩ := h.diameter _ _ he
  exact ⟨ha,fun hx => hb (hh hx) hx⟩

theorem limit (ω : M.Trial) :
    ((2:ℝ)^n)^2 * M.error (M.prefer L bad) ω ^ 2 ≤
      K^2 + (K*2^b)^2 * flag (bad ω.1) := by
  have he : 0 ≤ (2:ℝ)^n * M.error (M.prefer L bad) ω :=
    mul_nonneg (by positivity) (norm_nonneg _)
  rw [← mul_pow]
  by_cases hx : bad ω.1
  · rw [flag,ite_eq_left hx,mul_one]
    exact (pow_le_pow_left₀ he (h.pair ω).1 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [flag,ite_eq_right hx,mul_zero,add_zero]
  exact pow_le_pow_left₀ he ((h.pair ω).2 hx) 2

theorem mean [IsProbabilityMeasure M.μ] :
    Integrable (fun ω => M.error (M.prefer L bad) ω ^ 2) M.law ∧
    ((2:ℝ)^n)^2 * (∫ ω, M.error (M.prefer L bad) ω ^ 2 ∂M.law) ≤ 24*K^2 := by
  have hi : Integrable (fun ω => M.error (M.prefer L bad) ω ^ 2) M.law := by
    refine (integrable_const ((K*2^b)^2)).mono'
      (((M.measurable_error _).pow_const (2:ℕ)).aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (h.pair ω).1) 2
  have hf : Integrable (fun ω : M.Trial => flag (bad ω.1)) M.law :=
    (integrable_const (1:ℝ)).mono' h.meas.aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (flag_nn _)];exact flag_le _)
  have hg := hf.const_mul ((K*2^b)^2)
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  refine (integral_mono (hi.const_mul _) ((integrable_const _).add hg) h.limit).trans ?_
  rw [integral_add' (integrable_const _) hg,integral_const,probReal_univ,one_smul,integral_const_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.rare (sq_nonneg _))).trans_eq ?_
  rw [mul_comm 2 b,pow_mul,mul_pow]
  field_simp
  ring

theorem mse [IsProbabilityMeasure M.μ] {g : ℕ} (hg : 24*K^2 ≤ (2:ℝ)^g)
    {z : ℝ} (hz : z + g ≤ (n:ℝ)) : M.MSE z (M.prefer L bad) := by
  refine ⟨h.mean.1,le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < ((2:ℝ)^n)^2)⟩
  refine (h.mean.2.trans hg).trans ?_
  rw [← Real.rpow_natCast (2:ℝ) g,← Real.rpow_natCast (2:ℝ) n,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) g]

end RiskControl

end ThreeSensors.Model

end
