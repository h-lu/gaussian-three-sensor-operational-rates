module

public import Rates.TinyMoves

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


open MeasureTheory Filter Real FD Empirical ProbabilityTheory
open BaseSample Shakes
variable {i j l : Sensor} (o : Order3 i j l) (q : ℚ)

def MeshTest (o : Order3 i j l) (p : Triple) (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Batch M q i j l,
    X.b * log 2 * a ≤ cost p (X.paid (X.u o)) + K * X.fee o

variable {M q} {p : Triple} {a : ℝ}

theorem meshTest_of_allow
    (h : Allow (fun X : Batch M q i j l => X.fee o)
      (fun X => (Batch.first M q o).D.scale X * a)
      (fun X => cost p ((Batch.first M q o).lengths X))) :
    M.MeshTest q o p a := h

theorem BaseSample.Batch.mixed (X : Batch M q i j l) (p : Triple) (K : ℝ)
    {S : Set M.X} (hs : ∀ b, X.x b ∈ S) :
    let g := fun x => M.paidTrial p X.c (x,X.s)
    let f := M.loadAt X.c X.s X.b X.good
    cost p (X.paid (X.u o)) + K * X.fee o =
      avg (fun x => mix S (X.u o) g (X.x x) + K *
        (mix S (X.u o) f (X.x x) + mix S (X.v o) f (X.x x) + mix S (X.z o) f (X.x x))) +
      K * X.baseFee := by
  dsimp only
  rw [X.cost_paid,avg_add,avg_mul,avg_add,avg_add,mix_avg hs,mix_avg hs,mix_avg hs,mix_avg hs,
    Batch.fee]
  unfold charge input
  ring

variable {K : ℝ} {S : Set M.X} {r d : ℝ} {c : M.Policy} {s : Seeds}
  {b n m : ℕ} {G : Set M.X}

theorem mixed_cost (hs : Stable M.μ S r d) (hp : 0 ≤ p) (hk : 0 ≤ K)
    (hc : Integrable (fun x => M.paidTrial p c (x,s)) M.μ)
    (hb : Integrable (fun x => M.sumBits c (x,s)) M.μ)
    (hf : Integrable (fun x => M.penalty c b (x,s)) M.μ)
    (hg : MeasurableSet G) (ht : (∫ x, M.outside c s G x ∂M.μ) ≤ 1)
    (hz : ∀ v : M.Copies q m o, ‖lhs o n v‖ ≤ d ∧ ‖rhs o n v‖ ≤ d ∧ ‖mid o n v‖ ≤ d) :
    let g := fun x => M.paidTrial p c (x,s)
    let f := M.loadAt c s b G
    let u := lhs (M:=M) (q:=q) (m:=m) o n
    let v := rhs (M:=M) (q:=q) (m:=m) o n
    let z := mid (M:=M) (q:=q) (m:=m) o n
    Balance M.μ r ((∫ x, g x ∂M.μ) + K * (3 * ((∫ x, M.penalty c b (x,s) ∂M.μ)+1)))
      (fun x => mix S u g x + K * (mix S u f x + mix S v f x + mix S z f x)) := by
  have gp (x : M.X) : 0 ≤ M.paidTrial p c (x,s) := mul_nonneg log_two_pos.le
    (cost_nonneg hp (fun i => zero_le_one.trans (M.bits_ge_one _ i _)))
  have h₁ := hs.average (fun j => (hz j).1)
    ((Valid.meas_paid c p).comp (measurable_id.prodMk measurable_const)) gp hc
  have hi : Integrable (M.loadAt c s b G) M.μ := hf.add (hb.indicator hg.compl)
  have hw (z : M.Copies q m o → M.X) (h : ∀ j, ‖z j‖ ≤ d) :=
    hs.average h (Valid.meas_load _ _ _ hg) (M.load_nonneg _ _ _ _) hi
  have h₂ := ((hw _ (fun j => (hz j).1)).add (hw _ (fun j => (hz j).2.1))).add
    (hw _ (fun j => (hz j).2.2))
  have he : (∫ x, M.loadAt c s b G x ∂M.μ) =
      (∫ x, M.penalty c b (x,s) ∂M.μ) + ∫ x, M.outside c s G x ∂M.μ :=
    integral_add hf (hb.indicator hg.compl)
  exact h₁.add ((h₂.upper (by linarith [he,ht])).mul hk)

end ThreeSensors.Model

end
