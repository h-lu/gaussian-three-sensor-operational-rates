module

public import Rates.HighLetters

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


abbrev Table := Bool → Bool → ℝ
def factor (z : ℝ) (u : Bool) : ℝ := if u then z else 9
def single (c : Table) (z : ℝ) :=
  (∑ a : Bool, ∑ b : Bool, factor z a * factor z b * c a b) / 100
def moment (c : Table) (z : ℝ) := (single c z)^10 / z^2

theorem single_nn {c : Table} {z : ℝ} (hc : ∀ a b, 0 < c a b) (hz : 0 < z) :
    0 ≤ single c z := by
  have hf (a) : 0 < factor z a := by unfold factor;split <;> positivity
  refine div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_) (by norm_num)
  exact (mul_pos (mul_pos (hf a) (hf b)) (hc _ _)).le

theorem moment_nn (c z) : 0 ≤ moment c z := div_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _)

theorem moment_S : (moment scoreS 0.525)^100 ≤ (2:ℝ)^3352 := by
  have hs : moment scoreS 0.525 ≤ 12269000000 := by
    norm_num [moment,single,Fintype.sum_bool,factor,scoreS]
  refine (pow_le_pow_left₀ (moment_nn _ _) hs 100).trans ?_
  rw [show 3352 = 8*419 by decide,show 419 = 400 + 19 by decide,pow_mul,pow_add]
  rw [show 400 = 4*100 by decide,pow_mul]
  norm_num

theorem moment_T : (moment scoreT 0.96)^100 ≤ (2:ℝ)^9 := by
  have hs : moment scoreT 0.96 ≤ 1.0641 := by
    norm_num [moment,single,Fintype.sum_bool,factor,scoreT]
  refine (pow_le_pow_left₀ (moment_nn _ _) hs 100).trans ?_
  norm_num

theorem bias : (2:ℝ)^468 * (9^9)^100 ≤ (10^10)^100 := by
  rw [show 468 = 4*117 by decide,pow_mul]
  norm_num

theorem big_power {a : ℝ} {n : ℕ} (h : a^100 ≤ (2:ℝ)^n) (k : ℕ) :
    a^(1000*k) ≤ (2:ℝ)^((n*10)*k) := by
  rw [show 1000*k = 100*(10*k) by ring,mul_assoc n,pow_mul a 100,pow_mul (2:ℝ) n]
  exact pow_le_pow_left₀ (by positivity) h _

end ThreeSensors.Projection

end
