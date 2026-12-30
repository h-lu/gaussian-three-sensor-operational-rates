module

public import Rates.Transfer
public import Rates.Inside

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Valid

open MeasureTheory Filter Real ProbabilityTheory FD
open scoped ENNReal Topology
variable {M : Model} (hm : M.Valid)
include hm


variable {p : Triple} {σ : Equiv.Perm Sensor}

theorem price_nonneg (hp : 0 ≤ p) (h : decreasing p σ) : 0 ≤ M.price M.mOut p σ := by
  obtain ⟨a,ha,he⟩ := (hm.outer_price hp h).1
  rw [← he]
  apply cost_nonneg hp
  intro i
  obtain ⟨j,l,o⟩ := Order3.with_first i
  obtain ⟨τ,rfl,rfl,rfl⟩ := o.perm
  exact (show 0 ≤ M.b100 (τ 0) from Nat.cast_nonneg _).trans (ha τ).1

theorem projected_lower (hp : 0 ≤ p) (h : decreasing p σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : ℝ), 0 ≤ b → ∀ c : M.Policy, M.FiniteLengths c →
      M.MSE b c → b * M.price M.mOut p σ - B ≤ cost p (M.lengths c) := by
  obtain ⟨K,hK,hk⟩ := Cloud.lower M hm hp h
  obtain ⟨C,hC,ht⟩ := hm.transfer
  let D := K * C + K * (2 + ∫ x, ‖x‖ ∂M.μ)
  have hp' := hm.price_nonneg hp h
  have hl := log_two_pos
  have hd : 0 ≤ D := by
    have hi : 0 ≤ ∫ x, ‖x‖ ∂M.μ := integral_nonneg fun _ => norm_nonneg _
    unfold D
    positivity
  refine ⟨M.price M.mOut p σ + D / log 2,by positivity,?_⟩
  intro b hb c hf he
  have he' := he.mono (Nat.floor_le hb)
  obtain ⟨hg,hg'⟩ := hm.mean_objective hf he' p hK
  have hh := ht c ⌊b⌋₊ (M.objective p K c ⌊b⌋₊)
    (⌊b⌋₊ * log 2 * M.price M.mOut p σ - K*C) hg (M.objective_nonneg hp hK _ _)
  have hu := hh (by
    intro X hc hx hδ
    have e := hk X
    rw [hc,hx,hδ] at e
    exact sub_le_iff_le_add.mpr e)
  apply (mul_le_mul_iff_right₀ hl).mp
  have hs := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one b).le
    (mul_nonneg hl.le hp')
  have hd' : log 2 * (D / log 2) = D := mul_div_cancel₀ _ hl.ne'
  unfold D at *
  linarith

theorem lower_at_cost (hp : 0 ≤ p) (h : decreasing p σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b : ℝ, 0 ≤ b →
      ENNReal.ofReal (b * M.price M.mOut p σ - B) ≤ M.operationalCost p b := by
  obtain ⟨B,hB,hb⟩ := hm.projected_lower hp h
  exact ⟨B,hB,fun b h₀ => le_iInf fun c => le_iInf fun hf =>
    ENNReal.ofReal_le_ofReal (hb b h₀ c hf.1 hf.2)⟩

theorem sequential_price {a : Triple} (ha : a ∈ M.sequential M.MSE)
    (hp : 0 ≤ p) (h : decreasing p σ) : M.price M.mOut p σ ≤ cost p a := by
  obtain ⟨_,b,hb,hc⟩ := ha
  obtain ⟨B,_,hB⟩ := hm.projected_lower hp h
  have ht : Tendsto (fun e : ℝ => cost p (a + fun _ => e)) (𝓝[>] 0) (𝓝 (cost p a)) := by
    have ht' : Continuous (fun e : ℝ => cost p (a + fun _ => e)) := by fun_prop
    simpa only [← Pi.zero_def,add_zero] using (ht'.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with e he
  have hlim : Tendsto (fun n => M.price M.mOut p σ - B / b n) atTop
      (𝓝 (M.price M.mOut p σ)) := by
    simpa using (tendsto_const_nhds (x:=M.price M.mOut p σ)).sub
      (tendsto_const_nhds (x:=B) |>.div_atTop hb)
  apply le_of_tendsto hlim
  filter_upwards [hc.feasibleAt hb he,hb.eventually (eventually_gt_atTop 0)] with n hn hn'
  obtain ⟨c,hf,hmse,hv⟩ := hn
  have hr : (fun i => M.lengths c i / b n) ≤ a + fun _ => e := by
    intro i
    apply (div_le_iff₀ hn').mpr
    simpa [add_mul] using hv i
  refine le_trans ?_ (cost_mono hp hr)
  rw [cost_div,sub_div' hn'.ne',div_le_div_iff_of_pos_right hn']
  rw [mul_comm]
  exact hB _ hn'.le c hf hmse

theorem sequential_outer : M.sequential M.MSE ⊆ M.outer := by
  intro a ha σ
  have f (p : Triple) (hp : 0 ≤ p) : ∃ x ∈ M.outer, cost p x ≤ cost p a := by
    obtain ⟨τ,hτ⟩ := exists_order p
    obtain ⟨x,hx,he⟩ := (hm.outer_price hp hτ).1
    exact ⟨x,hx,he.le.trans (hm.sequential_price ha hp hτ)⟩
  let i := σ 0
  let j := σ 1
  let z : Sensor → Triple := fun k l => if k = l then 1 else 0
  have hz (k) : 0 ≤ z k := by intro l;change (0 : ℝ) ≤ _;unfold z; split <;> norm_num
  have h1 : 0 ≤ (1 : Triple) := zero_le_one
  have ez (k) (x : Triple) : cost (z k) x = x k := by simp [cost,z]
  have e1 (x : Triple) : cost 1 x = ∑ l, x l := by simp [cost]
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨x,hx,h⟩ := f (z i) (hz _)
    rw [ez,ez] at h
    exact (hx σ).1.trans h
  · obtain ⟨x,hx,h⟩ := f (z i + z j) (add_nonneg (hz _) (hz _))
    have eg (y : Triple) : cost (z i + z j) y = y i + y j := by
      rw [← ez i y,← ez j y]
      simp only [cost,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    rw [eg,eg] at h
    exact (hx σ).2.1.trans h
  · obtain ⟨x,hx,h⟩ := f (1 + z i) (add_nonneg h1 (hz _))
    have eg (y : Triple) : cost (1 + z i) y = (∑ l, y l) + y i := by
      rw [← ez i y,← e1 y]
      simp only [cost,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    rw [eg,eg] at h
    exact (hx σ).2.2.1.trans h
  · obtain ⟨x,hx,h⟩ := f 1 h1
    rw [e1,e1] at h
    exact (hx σ).2.2.2.trans h

end ThreeSensors.Model.Valid

end
