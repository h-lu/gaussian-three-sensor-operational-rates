module

public import Rates.BatchBound

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Gaussian

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
theorem transfer_z {ν : Measure V} [ν.IsAddRightInvariant] {f : V → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (he : μ = ν.withDensity (fun x => ENNReal.ofReal (f x)))
    {S : Set V} (hs : MeasurableSet S) {r : ℝ} (hr : 0 < r) {z : V}
    (hz : ∀ x ∈ S, r * f x ≤ f (x+z))
    {g : V → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (hi : Integrable g μ) :
    Integrable (S.indicator fun x => g (x+z)) μ ∧
      r * (∫ x, S.indicator (fun y => g (y+z)) x ∂μ) ≤ ∫ x, g x ∂μ := by
  let H := S.indicator fun x => g (x+z)
  have hm : Measurable H := (hg.comp (measurable_id.add_const _)).indicator hs
  have hn' : ∀ x, 0 ≤ H x := Set.indicator_nonneg fun _ _ => hn _
  have hlt : ∀ᵐ x ∂ν, ENNReal.ofReal (f x) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [he,integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal hlt] at hi
  rw [he,integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal hlt,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal hlt,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal hlt]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] at hi ⊢
  have hu : Integrable (fun x => f (x+z)*g (x+z)) ν :=
    ((measurePreserving_add_right ν z).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hl (x) : r * (f x * H x) ≤ f (x+z)*g (x+z) := by
    by_cases h : x ∈ S
    · rw [← mul_assoc,show H x = g (x+z) from Set.indicator_of_mem h _]
      exact mul_le_mul_of_nonneg_right (hz x h) (hn _)
    rw [show H x = 0 from Set.indicator_of_notMem h _,mul_zero,mul_zero]
    exact mul_nonneg (hp _) (hn _)
  have hh : Integrable (fun x => f x * H x) ν := by
    apply (hu.const_mul r⁻¹).mono_nonneg (hf.mul hm).aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (hp _) (hn' _))
    exact Eventually.of_forall fun x => (le_inv_mul_iff₀ hr).mpr (hl x)
  refine ⟨hh,?_⟩
  have hv := integral_mono (hh.const_mul r) hu hl
  rw [integral_const_mul,integral_add_right_eq_self (fun y => f y * g y) z] at hv
  exact hv

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem likelihood (c : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {f : V →ₗ[ℝ] ℝ}
    {K : ℝ} (hk : 0 < K) (h : ∀ x, |f x| ≤ K*‖x‖) (x z : V) (hz : ‖z‖ ≤ 1) :
    exp (-((3*K+2*|c|)*K/(2*v)) * (1+‖x‖)*‖z‖) * gaussianPDFReal c v (f x) ≤
      gaussianPDFReal c v (f (x+z)) := by
  have hv' : (0:ℝ) < v := by positivity
  have h₁ : (f (x+z)-c)^2 - (f x-c)^2 ≤ ((3*K+2*|c|)*(1+‖x‖))*(K*‖z‖) := by
    rw [map_add,show (f x + f z - c)^2 - (f x - c)^2 = (f x + f x + f z - (c+c))*f z by ring]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    apply mul_le_mul _ (h z) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    linarith [mul_nonneg hk.le (norm_nonneg x),abs_add_le (f x + f x) (f z),abs_add_le (f x) (f x),
      abs_add_le c c,h x,h z,mul_le_of_le_one_right hk.le hz,
      mul_nonneg (abs_nonneg c) (norm_nonneg x)]
  rw [gaussianPDFReal_def,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  field_simp
  linarith

end ThreeSensors.Gaussian

end
