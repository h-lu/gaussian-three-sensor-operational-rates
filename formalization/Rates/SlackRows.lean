module

public import Rates.Slack

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun


variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)

variable {i j l : Sensor} (o : Order3 i j l) {q : ℚ} (h : M.Exception q) (hm : M.Valid)

include o hm in
theorem slack_pair (q : ℚ) :
    Allow R.D.w (R.slack q i)
      (fun t => R.lengths t j + R.lengths t l - R.D.scale t * M.b110 j l) := by
  have hs := R.side_charge o M.small_le
  rw [M.rd_pair_small o] at hs
  refine (((R.pair o.rot hm).add hs).add (R.slack_upper q i)).imp fun t => ?_
  rw [M.b110_eq o.rot hm]
  unfold extra lengths save
  linarith

include o in
theorem slack_with :
    Allow R.D.w (fun t => R.save i t + R.phi M.N t + R.slack q j t + R.slack q l t)
      (fun t => R.D.scale t * (M.w i + M.qi i + M.rd M.C₀)) := by
  have hs := R.adjacent_charge o M.small_le
  rw [M.rd_node_small o,M.small_shared] at hs
  refine (((R.with_N o).add hs).add ((R.slack_upper q j).add (R.slack_upper q l))).imp fun t => ?_
  unfold extra
  linarith

include o hm h in
theorem slack_double :
    Allow R.D.w (R.slack q j)
      (fun t => (∑ a, R.lengths t a) + R.lengths t i - R.D.scale t * M.b211 i j l) := by
  rw [M.b211_eq o hm,min_eq_left (h.branch i).1]
  refine (((R.budget o hm).add (R.slack_with (q:=q) o)).add (R.slack_nonneg q l)).imp fun t => ?_
  rw [R.total_eq,Pi.zero_apply,save]
  unfold lengths
  linarith

include o hm h in
theorem saving_single :
    Allow R.D.w R.saving (fun t => R.lengths t i - R.D.scale t * M.b100 i) := by
  refine (((R.budget o hm).add (R.slack_with (q:=q) o)).add
    ((R.slack_nonneg q j).add (R.slack_nonneg q l))).imp fun t => ?_
  rw [R.total_eq,Pi.zero_apply,save,saving,M.b111_eq hm,M.b100_eq]
  unfold lengths
  linarith [mul_le_mul_of_nonneg_left (h.branch i).2 (R.D.scale_nonneg t)]

include o h hm in
theorem slack_total :
    Allow R.D.w (R.slack q i)
      (fun t => 2 * ((∑ a, R.lengths t a) - R.D.scale t * M.b111 M.mOut)) := by
  have hs := R.sides_bound o M.small_le
  rw [← show M.qSmall = M.rd (M.edgeSum M.small) from rfl,M.rd_edges_small o,
    M.small_shared] at hs
  have hd := (R.slack_upper q i).add ((R.slack_upper q j).add (R.slack_upper q l))
  have he := (R.slack_nonneg q j).add (R.slack_nonneg q l)
  refine (((((R.N_upper o).add hs).add hd).add he).add ((R.budget o hm).mul 2)).imp fun t => ?_
  rw [R.total_eq,Pi.zero_apply,M.b111_eq hm,h.outer_eq,M.tOf_half]
  unfold extra ell
  linarith

end ThreeSensors.Model.FiniteRun

end
