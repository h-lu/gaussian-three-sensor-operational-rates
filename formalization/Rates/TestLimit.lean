module

public import Rates.TestSeed

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.MeshTest

open MeasureTheory Filter Real ProbabilityTheory FD Empirical BaseSample Shakes
open scoped Topology ENNReal
variable {M : Model} {q : ℚ} {i j l : Sensor} {o : Order3 i j l} {p : Triple} {a : ℝ}
  (H : M.MeshTest q o p a) (hm : M.Valid) (hp : 0 ≤ p)
include H hm hp

theorem nat_lower {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ B : ℝ, ∀ (b : ℕ) (c : M.Policy), M.FiniteLengths c → M.MSE b c →
      b * ((1-δ)^2 * a) - B ≤ cost p (M.lengths c) := by
  let := hm.prob
  obtain ⟨A,K,hK,h⟩ := H.seed_bound hm hp hδ hδ'
  refine ⟨((1-δ)^2*A + K*(3 + ∫ x, ‖x‖ ∂M.μ)) / log 2,?_⟩
  intro b c hf he
  obtain ⟨h₁,h₁'⟩ := Valid.mean_paid hf p
  obtain ⟨h₂,h₂'⟩ := hm.mean_penalty he
  have h₃ : Integrable (M.sumBits c) M.law := integrable_finsetSum _ fun i _ => hf i
  unfold law at h₁ h₂ h₃ h₁' h₂'
  have hl : (∫ _ : Seeds, (1-δ)^2 * (b * log 2 * a - A) ∂seedLaw) ≤
      ∫ s : Seeds, (∫ x, M.paidTrial p c (x,s) ∂M.μ) +
        K * ((∫ x, M.penalty c b (x,s) ∂M.μ) + 1) ∂seedLaw := by
    refine integral_mono_ae (integrable_const _) (h₁.integral_prod_right.add
      ((h₂.integral_prod_right.add (integrable_const (1:ℝ))).const_mul K)) ?_
    filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae,h₃.prod_left_ae] with s hs ht hu
    exact h _ _ _ hs hu ht
  have he' : Integrable (fun s => (∫ x, M.penalty c b (x,s) ∂M.μ) + 1) seedLaw :=
    h₂.integral_prod_right.add (integrable_const _)
  rw [integral_const,integral_add h₁.integral_prod_right (he'.const_mul K),
    integral_const_mul,integral_add h₂.integral_prod_right (integrable_const _),
    integral_const,← integral_prod_symm _ h₁,← integral_prod_symm _ h₂,h₁'] at hl
  simp only [probReal_univ,one_smul] at hl
  apply (mul_le_mul_iff_right₀ log_two_pos).mp
  rw [mul_sub,mul_div_cancel₀ _ log_two_pos.ne']
  linarith [mul_le_mul_of_nonneg_left h₂' hK]

theorem real_lower {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ B : ℝ, ∀ (b : ℝ), 0 ≤ b → ∀ c : M.Policy, M.FiniteLengths c → M.MSE b c →
      b * ((1-δ)^2 * a) - B ≤ cost p (M.lengths c) := by
  obtain ⟨B,h⟩ := H.nat_lower hm hp hδ hδ'
  refine ⟨B + |(1-δ)^2 * a|,fun b hb c hf he => ?_⟩
  refine le_trans ?_ (h ⌊b⌋₊ c hf (he.mono (Nat.floor_le hb)))
  have hl : 0 ≤ b-⌊b⌋₊ := sub_nonneg.mpr (Nat.floor_le hb)
  have hu : b-⌊b⌋₊ ≤ (1:ℝ) := by linarith [Nat.lt_floor_add_one b]
  linarith [mul_le_mul_of_nonneg_left (le_abs_self ((1-δ)^2*a)) hl,
    mul_le_mul_of_nonneg_right hu (abs_nonneg ((1-δ)^2*a))]

theorem sequential {v : Triple} (hv : v ∈ M.sequential M.MSE) : a ≤ cost p v := by
  obtain ⟨_,b,hb,hc⟩ := hv
  have ht : Tendsto (fun δ : ℝ => (1-δ)^2 * a) (𝓝[>] 0) (𝓝 a) := by
    have h₀ : Continuous (fun δ : ℝ => (1-δ)^2 * a) := by fun_prop
    simpa using (h₀.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  have ht' : Tendsto (fun e : ℝ => cost p (v + fun _ => e)) (𝓝[>] 0) (𝓝 (cost p v)) := by
    have h₀ : Continuous (fun e : ℝ => cost p (v + fun _ => e)) := by fun_prop
    simpa only [← Pi.zero_def,add_zero] using (h₀.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  apply le_of_tendsto_of_tendsto ht ht'
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/2 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hδ] with δ hδ₀ hδ'
  obtain ⟨B,hB⟩ := H.real_lower hm hp hδ₀ hδ'.le
  have hlim : Tendsto (fun n => (1-δ)^2*a - B / b n) atTop (𝓝 ((1-δ)^2*a)) := by
    simpa using (tendsto_const_nhds (x:=(1-δ)^2*a)).sub
      (tendsto_const_nhds (x:=B) |>.div_atTop hb)
  apply le_of_tendsto hlim
  filter_upwards [hc.feasibleAt hb hδ₀,hb.eventually (eventually_gt_atTop 0)] with n hn hn'
  obtain ⟨c,hf,hmse,hr⟩ := hn
  have hl : (fun i => M.lengths c i / b n) ≤ v + fun _ => δ := by
    intro i
    apply (div_le_iff₀ hn').mpr
    simpa [add_mul] using hr i
  refine le_trans ?_ (cost_mono hp hl)
  rw [cost_div,sub_div' hn'.ne',div_le_div_iff_of_pos_right hn',mul_comm]
  exact hB _ hn'.le c hf hmse

end ThreeSensors.Model.MeshTest

end
