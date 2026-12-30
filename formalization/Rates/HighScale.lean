module

public import Rates.HighRisk

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


open Filter
open scoped Topology

def depth (t : ℕ) := 67090*t
def count (r t : ℕ) := 1000*(r*t)
def short (r t : ℕ) := 62411*(r*t) + 3*r
def wide (r t : ℕ) := 7091*(r*t) + 3*r
def extra (r t : ℕ) := 1130*(r*t)

structure Large (r t : ℕ) : Prop where
  rank : 6000 ≤ r
  pos : 0 < t
  slack : (1000000*(r*t)+1)^2 ≤ 2^t

theorem eventually_large {r : ℕ} (hr : 6000 ≤ r) : ∀ᶠ t in atTop, Large r t := by
  let C : ℝ := 1000000*r+1
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ)<2)).const_mul (C^2)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with t ht hp
  refine ⟨hr,hp,?_⟩
  change C^2 * ((t:ℝ)^2 / 2^t) < 1 at ht
  rw [← mul_div_assoc,← mul_pow,div_lt_iff₀ (by positivity),one_mul] at ht
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast hp
  have hh : ((1000000:ℝ)*((r:ℝ)*t)+1)^2 ≤ 2^t :=
    (pow_le_pow_left₀ (by positivity) (by unfold C;linarith : (1000000:ℝ)*(r*t)+1 ≤ C*t) 2).trans ht.le
  exact_mod_cast hh

namespace Large
variable {r t : ℕ} (h : Large r t)
include h

theorem t_le : t ≤ r*t := Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) h.rank)

theorem depth_pos : 2 ≤ depth t := by unfold depth;have := h.pos;omega
theorem hash_pos : 2 ≤ extra r t := by unfold extra;have := h.t_le;have := h.pos;omega

theorem exponent : t + 2*depth t ≤ 23*(r*t) := by
  have hs := Nat.mul_le_mul_right t h.rank
  unfold depth
  omega

theorem tail_le : tail (r*t) ≤ 1/(2:ℝ)^(2*depth t) := by
  have ha : ((10000:ℝ)*((r:ℝ)*t)+1)^2 ≤ 2^t := by
    have hh : (10000*(r*t)+1)^2 ≤ 2^t :=
      le_trans (Nat.pow_le_pow_left (by omega : 10000*(r*t)+1 ≤ 1000000*(r*t)+1) _) h.slack
    exact_mod_cast hh
  unfold tail
  rw [Nat.cast_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h.exponent

theorem small_risk : 2*tail (r*t) ≤ 1/2 := by
  have hl : (4:ℝ) ≤ 2^(2*depth t) := by
    convert pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 2 ≤ 2*depth t by have := h.depth_pos;omega) using 1
    norm_num
  refine (mul_le_mul_of_nonneg_left h.tail_le (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hl]

theorem overhead : 2*(2*depth t)*(10000*(r*t)+1) ≤ 2^(r*t) := by
  have ha : 2*(2*depth t) ≤ 1000000*(r*t)+1 := by unfold depth;have := h.t_le;omega
  exact (Nat.mul_le_mul ha (by omega : 10000*(r*t)+1 ≤ 1000000*(r*t)+1)).trans
    (by rw [← sq]; exact h.slack.trans (Nat.pow_le_pow_right (by decide) h.t_le))
end Large

end ThreeSensors.Projection

end
