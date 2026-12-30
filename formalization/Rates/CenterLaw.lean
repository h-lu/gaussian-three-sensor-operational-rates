module

public import Rates.CenterSeed

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Experiment


open Cross FD Real Empirical MeasureTheory ProbabilityTheory Filter
variable {M : Model} {σ : Equiv.Perm Sensor} (T : M.TestBasis σ) (hm : M.Valid)


include hm
theorem at_seeds {c : M.Policy} {b : ℕ} (he : M.AlmostSure b c) :
    ∀ᵐ s ∂seedLaw, ∀ᵐ x ∂M.μ, M.error c (x,s) ≤ ((2:ℝ)^b)⁻¹ := by
  let := hm.prob
  refine (Measure.ae_ae_comm (p:=fun x s => M.error c (x,s) ≤ ((2:ℝ)^b)⁻¹)
    (measurableSet_le (M.measurable_error c) measurable_const)).mp ?_
  apply Measure.ae_ae_of_ae_prod (p:=fun ω => M.error c ω ≤ ((2:ℝ)^b)⁻¹)
  simpa only [AlmostSure,law,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] using he

theorem mean :
    ∃ a K C D : ℝ, 0 < a ∧ 0 ≤ K ∧ 0 ≤ C ∧ 0 < D ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ b n l : ℕ, l ≤ n → n ≤ b →
    ((l:ℝ)+3)*a*2^n ≤ (2:ℝ)^b → (∀ p : Index M σ l, ‖T.shifts n p‖ ≤ D*δ^2) →
    ∀ c, M.FiniteLengths c → M.MSE b c →
    (M.mStar σ + M.remStar σ ≤ 8 ∨ M.AlmostSure b c) →
    (1-δ)^2 * (l * log 2 * level M σ - K * (C + (1 + log (2+(l:ℝ))))) ≤
       log 2 * cost 1 (M.lengths c) + K * (2 + ∫ x, ‖x‖ ∂M.μ) := by
  let := hm.1
  obtain ⟨a,K,C,ha,hK,hC,h⟩ := seed T hm
  obtain ⟨D,hD,hg⟩ := stable_gaussian hm.2.1 hm.2.2.1.norm
  refine ⟨a,K,C,D,ha,hK,hC,hD,?_⟩
  intro δ hd hd' b n l hl hn hb hz c hf he hcase
  obtain ⟨S,hS⟩ := hg δ hd hd'
  obtain ⟨hi,hv⟩ := hm.mean_objective hf he 1 hK
  unfold law at hi hv
  have hs : ∀ᵐ s ∂seedLaw, M.mStar σ + M.remStar σ ≤ 8 ∨
      ∀ᵐ x ∂M.μ, M.error c (x,s) ≤ ((2:ℝ)^b)⁻¹ := by
    rcases hcase with hdim|hgood
    · exact Eventually.of_forall fun _ => Or.inl hdim
    exact (at_seeds hm hgood).mono fun _ e => Or.inr e
  let B := (1-δ)^2 * (l * log 2 * level M σ - K * (C + (1 + log (2+(l:ℝ)))))
  have hw : (∫ _ : Seeds, B ∂seedLaw) ≤
      ∫ s, (∫ x, M.objective 1 K c b (x,s) ∂M.μ) ∂seedLaw := by
    apply integral_mono_ae (integrable_const _) hi.integral_prod_right
    filter_upwards [hi.prod_left_ae,hs] with s hi' hs'
    exact h _ _ S hS b n l hl hn hb hz c s hi' hs'
  rw [integral_const,probReal_univ,one_smul,← integral_prod_symm _ hi] at hw
  exact hw.trans hv

end ThreeSensors.Model.TestBasis.Experiment

end
