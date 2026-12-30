module

public import Rates.TestLimit
public import Rates.CostBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


open Filter
open scoped Topology

def unitAt (i : Sensor) : Triple := fun k => if i = k then 1 else 0
theorem unitAt_nonneg (i : Sensor) : 0 ≤ unitAt i := by
  intro l
  change (0:ℝ) ≤ _
  unfold unitAt
  split <;> norm_num

theorem cost_join (p q a : Triple) : cost (p + q) a = cost p a + cost q a := by
  simp only [cost,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem cost_scale_left (p a : Triple) (d : ℝ) : cost (d • p) a = d * cost p a := by
  simp only [cost,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem cost_unit (i : Sensor) (a : Triple) : cost (unitAt i) a = a i := by
  simp [cost,unitAt]

@[simp] theorem cost_all (a : Triple) : cost 1 a = ∑ i, a i := by simp [cost]

namespace Model
open BaseSample
variable {M : Model} {q : ℚ} {i j l : Sensor} {p a : Triple} {b : ℝ}

namespace FiniteRun
variable {Ω : Type*} (R : M.FiniteRun Ω) {D η : ℝ}

theorem weighted {i j l : Sensor} (o : Order3 i j l) (h : M.Exception q) (hm : M.Valid)
    (hd : 0 ≤ D) (he : 0 ≤ η)
    (hg : Allow R.D.w R.saving (fun t => D * R.slack q i t + η * R.slack q j t))
    (ht : Allow R.D.w (R.slack q i)
      (fun t => cost p (R.lengths t) - R.D.scale t * b)) :
    Allow R.D.w (fun t => R.D.scale t * (M.b111 M.mIn + D*b + 2*η*M.b111 M.mOut))
      (fun t => cost (1 + D • p + (2*η) • (1:Triple)) (R.lengths t)) := by
  refine ((hg.add (ht.mul D hd)).add ((R.slack_total o.rot h hm).mul η he)).imp fun t => ?_
  rw [saving,cost_join,cost_join,cost_scale_left,cost_scale_left,cost_all]
  linarith

end FiniteRun

variable (hm : M.Valid) (h : M.Exception q) (ha : a ∈ M.sequential M.MSE)
  (o : Order3 i j l)
include hm h ha o

theorem Valid.total_at_tight (hp : 0 ≤ p) (hb : cost p a = b)
    (ht : let R := Batch.first M q o
      Allow R.D.w (R.slack q i) (fun t => cost p (R.lengths t) - R.D.scale t * b)) :
    M.b111 M.mIn ≤ ∑ i, a i := by
  have hu : Tendsto (fun η : ℝ => (∑ i, a i) + 2*η*((∑ i, a i) - M.b111 M.mOut))
      (𝓝[>] 0) (𝓝 (∑ i, a i)) := by
    have hc : Continuous (fun η : ℝ => (∑ i, a i) + 2*η*((∑ i, a i) - M.b111 M.mOut)) :=
      by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  apply ge_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin] with η he
  change (0:ℝ) < η at he
  obtain ⟨D,hd,hg⟩ := Batch.gain o h hm he
  have hx := (Batch.first M q o).weighted o h hm hd he.le hg ht
  have hy := (meshTest_of_allow o hx).sequential hm
    (add_nonneg (add_nonneg zero_le_one (smul_nonneg hd hp))
      (smul_nonneg (by positivity) zero_le_one)) ha
  rw [cost_join,cost_join,cost_scale_left,cost_scale_left,cost_all,hb] at hy
  linarith

theorem Valid.total_single (hb : a i = M.b100 i) :
    M.b111 M.mIn ≤ ∑ i, a i := by
  let R := Batch.first M q o
  have hx : Allow R.D.w (fun t => R.D.scale t * (M.b111 M.mIn + M.b100 i))
      (fun t => cost (1 + unitAt i) (R.lengths t)) := by
    refine (R.saving_single o h hm).imp fun t => ?_
    rw [cost_join,cost_unit,cost_all,FiniteRun.saving]
    linarith
  have hy := (meshTest_of_allow o hx).sequential hm (add_nonneg zero_le_one (unitAt_nonneg _)) ha
  rw [cost_join,cost_unit,cost_all,hb] at hy
  linarith

theorem Valid.total_pair (hb : a i + a j = M.b110 i j) :
    M.b111 M.mIn ≤ ∑ i, a i := by
  refine hm.total_at_tight h ha o.rot' (add_nonneg (unitAt_nonneg i) (unitAt_nonneg j))
    (b:=M.b110 i j) (by rwa [cost_join,cost_unit,cost_unit]) ?_
  simpa only [cost_join,cost_unit] using (Batch.first M q o.rot').slack_pair o.rot' hm q

theorem Valid.total_double (hb : (∑ k, a k) + a i = M.b211 i j l) :
    M.b111 M.mIn ≤ ∑ i, a i := by
  refine hm.total_at_tight h ha o.swap (add_nonneg zero_le_one (unitAt_nonneg i))
    (b:=M.b211 i j l) (by rwa [cost_join,cost_unit,cost_all]) ?_
  simpa only [cost_join,cost_unit,cost_all] using (Batch.first M q o.swap).slack_double o h hm

omit o in
theorem Valid.total_strict : M.b111 M.mOut < ∑ i, a i := by
  have hl := (hm.sequential_outer ha 1).2.2.2
  apply lt_of_le_of_ne hl
  intro he
  let R := Batch.first M q Order3.base
  have ht : Allow R.D.w (R.slack q 0) (fun t =>
      cost ((2:ℝ) • (1:Triple)) (R.lengths t) - R.D.scale t * (2 * M.b111 M.mOut)) := by
    refine (R.slack_total Order3.base h hm).imp fun t => ?_
    rw [cost_scale_left,cost_all]
    linarith
  have hs := hm.total_at_tight h ha Order3.base (smul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (zero_le_one : (0:Triple) ≤ 1)) (b:=2 * M.b111 M.mOut)
    (by rw [cost_scale_left,cost_all,he]) ht
  have hh := h.gap_pos
  unfold gap at hh
  unfold b111 at he hs
  linarith
end Model

end ThreeSensors

end
