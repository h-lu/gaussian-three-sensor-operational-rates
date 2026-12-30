module

public import Rates.FourRows
public import Rates.SmallBalls
public import Solution.Cost

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


open FD Real MeasureTheory

variable (M : Model)

def penalty (c : M.Policy) (b : ℕ) (ω : M.Trial) : ℝ :=
  1 + ‖ω.1‖ + ((2:ℝ)^b)^2 * M.error c ω ^ 2

theorem penalty_one (c : M.Policy) (b : ℕ) (ω : M.Trial) :
    1 ≤ M.penalty c b ω := by
  unfold penalty
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (by positivity))

theorem penalty_norm (c : M.Policy) (b : ℕ) (ω : M.Trial) :
    ‖ω.1‖ ≤ M.penalty c b ω := by
  unfold penalty
  exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))

theorem penalty_error (c : M.Policy) (b : ℕ) (ω : M.Trial) :
    (2:ℝ)^b * M.error c ω ≤ M.penalty c b ω := by
  unfold penalty
  rw [← mul_pow]
  nlinarith [sq_nonneg ((2:ℝ)^b * M.error c ω - 1/2),norm_nonneg ω.1]

def paidTrial (p : Triple) (c : M.Policy) (ω : M.Trial) : ℝ :=
  log 2 * cost p (fun i => M.bits c i ω)

def objective (p : Triple) (K : ℝ) (c : M.Policy) (b : ℕ) (ω : M.Trial) : ℝ :=
  M.paidTrial p c ω + K * M.penalty c b ω

theorem objective_nonneg {p : Triple} (hp : 0 ≤ p) {K : ℝ} (hk : 0 ≤ K)
    (c : M.Policy) (b : ℕ) (ω : M.Trial) : 0 ≤ M.objective p K c b ω :=
  add_nonneg (mul_nonneg log_two_pos.le (cost_nonneg hp
    (fun i => zero_le_one.trans (M.bits_ge_one c i ω))))
      (mul_nonneg hk (zero_le_one.trans (M.penalty_one c b ω)))

/-- An empirical input with one fixed value of the four independent seeds.
The grid is used only for information estimates. Encoder and decoder outputs,
costs and reconstruction errors are evaluated on the original inputs. -/
structure Cloud where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  c : M.Policy
  s : Seeds
  x : I → M.X
  n : ℕ
  b : ℕ
  hb : b ≤ n
  δ : ℝ
  hδ : 0 ≤ δ
  full : n * log 2 * finrank ℝ M.X ≤ FD.H (grid n (fun i => off ⊥ (x i))) + δ
  localize : ∀ a i j, grid n (fun i => off (M.reading a).ker (x i)) i j →
    M.messages c (x i,s) a = M.messages c (x j,s) a

attribute [instance] Cloud.fin Cloud.ne

namespace Cloud
variable {M} (X : M.Cloud)

def trial (i : X.I) : M.Trial := (X.x i,X.s)
def word (a : Sensor) (i : X.I) := M.messages X.c (X.trial i) a
def charge (a : Sensor) : ℝ := log 2 * avg (fun i => M.bits X.c a (X.trial i))
def fee : ℝ := X.δ + avg (fun i => M.penalty X.c X.b (X.trial i))

theorem le_fee {f : X.I → ℝ} (hf : ∀ i, f i ≤ M.penalty X.c X.b (X.trial i)) :
    avg f ≤ X.fee := (avg_mono hf).trans (le_add_of_nonneg_left X.hδ)

theorem one_le_fee : 1 ≤ X.fee := by
  simpa using X.le_fee (f:=fun _ => 1) (fun i => M.penalty_one _ _ _)

theorem delta_le_fee : X.δ ≤ X.fee :=
  le_add_of_nonneg_right (avg_nonneg fun _ => zero_le_one.trans (M.penalty_one _ _ _))

theorem cost_eq (p : Triple) :
    cost p X.charge = avg (fun i => M.paidTrial p X.c (X.trial i)) := by
  simp only [cost,charge,paidTrial,avg,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem obj_eq (p : Triple) (K : ℝ) :
    cost p X.charge + K * X.fee =
      avg (fun i => M.objective p K X.c X.b (X.trial i)) + K * X.δ := by
  simp only [X.cost_eq,objective,fee,avg_add,avg_mul]
  ring

variable (M)
def frame : Frame M.Cloud M.X where
  I X := X.I
  x X := X.x
  n X := X.n
  b X := X.b
  hb X := X.hb
  w X := X.fee
  pos X := X.one_le_fee
  first X := X.le_fee (fun i => M.penalty_norm _ _ (X.trial i))
  prior X := X.full.trans (add_le_add_right X.delta_le_fee _)

def asRun : M.FiniteRun M.Cloud where
  D := frame M
  msg a X := Setoid.ker (X.word a)
  rate a X := X.charge a
  pay a X := H_word (X.c.prefixFree a) (X.c.nonemptyWords a)
    (fun i => X.c.send_mem a (M.reading a (X.x i),X.s.1 a))
  fixed a := Allow.exact fun X => by
    have hl : grid X.n (fun i => off (M.reading a).ker (X.x i)) ≤ Setoid.ker (X.word a) :=
      fun {i j} h => X.localize a i j h
    exact (h_zero hl).le
  recover := by
    refine ⟨fun X i => X.c.decode (M.messages X.c (X.trial i),X.s.2),?_,?_⟩
    · intro X i j hij
      have he : M.messages X.c (X.trial i) = M.messages X.c (X.trial j) :=
        funext fun a => (show (⨅ b, Setoid.ker (X.word b)) ≤ Setoid.ker (X.word a) from
          iInf_le _ a) hij
      exact congrArg (fun z => X.c.decode (z,X.s.2)) he
    · intro X
      apply X.le_fee
      intro i
      rw [norm_sub_rev]
      exact M.penalty_error _ _ (X.trial i)

theorem lower (hm : M.Valid) {p : Triple} {σ : Equiv.Perm Sensor} (hp : 0 ≤ p)
    (h : decreasing p σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : M.Cloud, X.b * log 2 * M.price M.mOut p σ ≤
      avg (fun i => M.objective p K X.c X.b (X.trial i)) + K * X.δ := by
  obtain ⟨K,hK,hX⟩ := (asRun M).price_lower hm hp h
  refine ⟨K,hK,fun X => ?_⟩
  rw [← X.obj_eq]
  exact hX X

end Cloud

end ThreeSensors.Model

end
