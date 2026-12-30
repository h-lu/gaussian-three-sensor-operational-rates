module

public import Rates.LogCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Valid


open MeasureTheory Filter Real TestBasis.Experiment
open scoped Topology ENNReal
variable {M : Model} {q : ℚ} (hm : M.Valid) (h : M.Exception q) (hq : harmonic q)
include hm h hq


theorem harmonic_total :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ b : ℝ in atTop, ∀ c, M.FiniteLengths c → M.MSE b c →
    (M.chi q ≤ 8 ∨ M.AlmostSure b c) →
    b * M.b111 M.mIn - B * logb 2 (2+b) ≤ cost 1 (M.lengths c) := by
  obtain ⟨B,hB,hb⟩ := integers (σ:=harmonicOrder q) hm
  rw [level_eq h hq] at hb
  have hv : 0 ≤ M.b111 M.mIn := (level_nn _ _).trans_eq (level_eq h hq)
  refine ⟨B+M.b111 M.mIn,add_nonneg hB hv,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hb,eventually_ge_atTop 0] with b hb' h₀
  intro c hf he hc
  have hd := Nat.floor_le h₀
  refine le_trans ?_ (hb' c hf (he.mono hd) (hc.imp (TestBasis.Experiment.small (M:=M) (q:=q)) ?_))
  · have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<2+(⌊b⌋₊:ℝ)) (add_le_add le_rfl hd)
    linarith only [mul_le_mul_of_nonneg_left hl hB,mul_le_mul_of_nonneg_left (one_log h₀) hv,
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one b).le hv]
  intro ha
  exact ha.mono fun _ hx => hx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg hd))

theorem seq_total {C : ℝ → M.Policy → Prop}
    (hc : ∀ b c, C b c → M.MSE b c ∧ (M.chi q ≤ 8 ∨ M.AlmostSure b c))
    {a : Triple} (ha : a ∈ M.sequential C) :
    M.b111 M.mIn ≤ cost 1 a := by
  obtain ⟨_,b,hb,hb'⟩ := ha
  obtain ⟨B,_,hB⟩ := hm.harmonic_total h hq
  have ht : Tendsto (fun e : ℝ => cost 1 (a + fun _ => e)) (𝓝[>] 0) (𝓝 (cost 1 a)) := by
    have ht' : Continuous (fun e : ℝ => cost 1 (a + fun _ => e)) := by fun_prop
    simpa only [← Pi.zero_def,add_zero] using (ht'.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with e he
  have hlim := (tendsto_const_nhds (x:=M.b111 M.mIn)).sub ((log_limit.comp hb).const_mul B)
  rw [mul_zero,sub_zero] at hlim
  apply le_of_tendsto hlim
  filter_upwards [hb'.feasibleAt hb he,hb.eventually (eventually_gt_atTop 0),hb.eventually hB]
    with n hn hn' hn''
  obtain ⟨c,hf,hc',hr⟩ := hn
  obtain ⟨he',hs⟩ := hc _ _ hc'
  have hl : (fun i => M.lengths c i / b n) ≤ a + fun _ => e := by
    intro i
    apply (div_le_iff₀ hn').mpr
    simpa [add_mul] using hr i
  refine le_trans ?_ (cost_mono zero_le_one hl)
  simp only [Function.comp_apply,cost_div,← mul_div_assoc]
  rw [sub_div' hn'.ne',div_le_div_iff_of_pos_right hn',mul_comm]
  exact hn'' _ hf he' hs

theorem harm_seq {C : ℝ → M.Policy → Prop}
    (hc : ∀ b c, C b c → M.MSE b c ∧ (M.chi q ≤ 8 ∨ M.AlmostSure b c))
    (hs : M.sequential C ⊆ M.sequential M.MSE) :
    M.sequential C ⊆ M.inner := by
  intro a ha σ
  have ho := hm.sequential_outer (hs ha) σ
  exact ⟨ho.1,ho.2.1,ho.2.2.1,by rw [← cost_all];exact hm.seq_total h hq hc ha⟩

theorem ae_inner :
    M.full M.AlmostSure = M.inner ∧ M.sequential M.AlmostSure = M.inner := by
  let := hm.prob
  have hs := hm.harm_seq h hq (fun _ _ e => ⟨e.mse,Or.inr e⟩) M.sequential_ae_subset_mse
  exact ⟨Set.Subset.antisymm ((M.full_subset_sequential _).trans hs) hm.inner_ae,
    Set.Subset.antisymm hs (hm.inner_ae.trans (M.full_subset_sequential _))⟩

theorem low_inner (hd : M.chi q ≤ 8) : M.allEqual M.inner :=
  hm.equal_all Set.Subset.rfl (hm.harm_seq h hq (fun _ _ e => ⟨e,Or.inl hd⟩) Set.Subset.rfl)

end ThreeSensors.Model.Valid

end
