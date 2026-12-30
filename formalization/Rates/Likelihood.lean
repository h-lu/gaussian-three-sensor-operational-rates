module

public import Rates.Translate

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Gaussian

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

theorem shifted_density [IsGaussian μ] (hs : μ.support = Set.univ) :
    ∃ (ν : Measure V) (f : V → ℝ) (B : ℝ), ν.IsAddRightInvariant ∧ Measurable f ∧
      (∀ x, 0 < f x) ∧ μ = ν.withDensity (fun x => ENNReal.ofReal (f x)) ∧ 0 ≤ B ∧
        ∀ x z, ‖z‖ ≤ 1 → exp (-B * (1+‖x‖)*‖z‖) * f x ≤ f (x+z) := by
  obtain ⟨n,e,c,v,hv,he⟩ := diagonal hs
  let vol := (volume : Measure (Fin n → ℝ))
  let ν := vol.map e.symm
  let f (x : V) := ∏ i, gaussianPDFReal (c i) (v i) (e x i)
  have hf : Continuous f := by
    have hc : Continuous e := e.continuous_of_finiteDimensional
    simp only [f,gaussianPDFReal_def]
    fun_prop
  have hm : Measurable e := e.continuous_of_finiteDimensional.measurable
  have hm' : Measurable e.symm := e.symm.continuous_of_finiteDimensional.measurable
  obtain ⟨K,hK,hk⟩ := upper_linear e.toLinearMap
  let b (i : Fin n) := ((3*K+2*|c i|)*K/(2*v i))
  have hb : ∀ i, 0 ≤ b i := by intro i;unfold b;positivity
  refine ⟨ν,f,∑ i, b i,⟨fun y => ?_⟩,hf.measurable,
    fun x => Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (hv i),?_,
    Finset.sum_nonneg (fun i _ => hb i),?_⟩
  · unfold ν
    have he' : (fun x : V => x + y) ∘ e.symm = e.symm ∘ (fun z => z + e y) := by
      ext1
      simp
    rw [Measure.map_map (by fun_prop) hm',he',← Measure.map_map hm' (by fun_prop),
      (measurePreserving_add_right vol _).map_eq]
  · unfold ν
    rw [← density_map _ hm' hf.measurable.ennreal_ofReal]
    have h : (μ.map e).map e.symm = μ := by
      rw [Measure.map_map hm' hm]
      simp [Function.comp_def]
    refine h.symm.trans ?_
    rw [he,product_density c v hv]
    simp [f,vol]
  intro x z hz
  have h₁ (i : Fin n) : ∀ y, |e y i| ≤ K*‖y‖ :=
    fun y => (norm_le_pi_norm (e y) i).trans (hk y)
  unfold f
  rw [← Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul,Real.exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
    (fun i _ => ?_)
  exact likelihood _ _ (hv i) (f:=(LinearMap.proj i).comp e.toLinearMap) hK (h₁ i) _ _ hz

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
theorem large_ball [IsProbabilityMeasure μ] (hi : Integrable (fun x => ‖x‖) μ)
    {δ : ℝ} (hd : 0 < δ) :
    1-δ < μ.real {x | δ * (1 + ‖x‖) ≤ 2 + ∫ y, ‖y‖ ∂μ} := by
  let B := 2 + ∫ y, ‖y‖ ∂μ
  let S := {x : V | δ * (1 + ‖x‖) ≤ B}
  have hb : 0 < B := by
    have hu : 0 ≤ ∫ y, ‖y‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    unfold B;linarith
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hI : Integrable (fun x => 1 + ‖x‖) μ := (integrable_const (μ:=μ) (1:ℝ)).add hi
  have hh := setIntegral_mono_on (integrable_const (μ:=μ) B).integrableOn
    (hI.const_mul δ).integrableOn hs.compl (fun x hx => (lt_of_not_ge hx).le)
  have h := hh.trans (setIntegral_le_integral (hI.const_mul δ)
    (Eventually.of_forall fun x => mul_nonneg hd.le (by positivity)))
  rw [setIntegral_const,measureReal_compl hs,probReal_univ,smul_eq_mul,
    integral_const_mul,integral_add (integrable_const _) hi,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  change 1-δ < μ.real S
  have he : δ * (1 + ∫ y, ‖y‖ ∂μ) < δ * B :=
    mul_lt_mul_of_pos_left (by unfold B; linarith) hd
  linarith [(mul_lt_mul_iff_left₀ hb).mp (h.trans_lt he)]

theorem gentle [IsGaussian μ] (hs : μ.support = Set.univ)
    (hi : Integrable (fun x => ‖x‖) μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ S : Set V, MeasurableSet S ∧
      1-δ < μ.real S ∧ ∀ z : V, ‖z‖ ≤ D*δ^2 → ∀ g : V → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
        Integrable g μ → Integrable (S.indicator fun x => g (x+z)) μ ∧
        (1-δ) * (∫ x, S.indicator (fun y => g (y+z)) x ∂μ) ≤ ∫ x, g x ∂μ := by
  obtain ⟨ν,f,B,hν,hf,hp,he,hb,hl⟩ := shifted_density hs
  let A := 2 + ∫ x, ‖x‖ ∂μ
  have ha : 0 < A := by
    have hx : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    unfold A;linarith
  let D := (B*A+1)⁻¹
  have hd : 0 < D := by unfold D;positivity
  have hu : D ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_nonneg hb ha.le])
  refine ⟨D,hd,fun δ hδ hδ' => ⟨_,measurableSet_le (by fun_prop) measurable_const,
    large_ball hi hδ,fun z hz g hg hn hI =>
      transfer_z hf (fun x => (hp x).le) he (measurableSet_le (by fun_prop) measurable_const)
        (by linarith) ?_ hg hn hI⟩⟩
  intro x hx
  change δ * (1 + ‖x‖) ≤ A at hx
  have hz' : ‖z‖ ≤ 1 := hz.trans ((mul_le_of_le_one_right hd.le (by nlinarith)).trans hu)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hp _).le) (hl x z hz')
  refine le_trans ?_ (add_one_le_exp _)
  have hh : B*A*D ≤ 1 := by
    unfold D
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have hr := calc
    B * (1+‖x‖) * ‖z‖ ≤ B * (1+‖x‖) * (D*δ^2) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = B * (δ*(1+‖x‖)) * D * δ := by ring
    _ ≤ B * A * D * δ := by gcongr
    _ ≤ δ := mul_le_of_le_one_left hδ.le hh
  linarith

end ThreeSensors.Gaussian

end
