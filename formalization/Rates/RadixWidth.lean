module

public import Rates.RadixWords

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Radix.Design


variable {q : ℚ} (D : Design q)

open Real

def depth (b : ℕ) : ℕ := ⌊(b:ℝ) / logb 2 D.B⌋₊
def gainAt (i : Sensor) := logb 2 (D.counts i)
def rate : Triple := fun i => 1 - D.gainAt i / logb 2 D.B
def width (g b : ℕ) (i : Sensor) : ℕ :=
  ⌈D.rate i * b + (g:ℝ) + 3 + D.gainAt i⌉₊

theorem log_pos : 0 < logb 2 D.B := logb_pos (by norm_num) (by exact_mod_cast D.base)
theorem gain_pos (i) : 0 < D.gainAt i := logb_pos (by norm_num) (by exact_mod_cast (D.good i).1)

theorem nonnegative : 0 ≤ D.rate := by
  intro i
  exact sub_nonneg.mpr ((div_le_one D.log_pos).mpr (logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast Nat.zero_lt_of_lt (D.good i).1) (by exact_mod_cast (D.good i).2)))

theorem total : ∑ i, D.rate i < 2 := by
  have h := logb_lt_logb (b:=2) (x:=D.B) (y:=(D.counts 0:ℝ)*D.counts 1*D.counts 2)
    (by norm_num) (by exact_mod_cast Nat.zero_lt_of_lt D.base) (by exact_mod_cast D.gain)
  have hp (i : Sensor) : (0:ℝ) < D.counts i := by exact_mod_cast Nat.zero_lt_of_lt (D.good i).1
  rw [logb_mul (by have := hp 0; have := hp 1; positivity) (hp _).ne',
    logb_mul (hp _).ne' (hp _).ne'] at h
  have h' := (one_lt_div D.log_pos).mpr h
  rw [add_div,add_div] at h'
  rw [Fin.sum_univ_three]
  unfold rate gainAt
  linarith

theorem offset_size (b : ℕ) {i x} (hx : x ∈ D.alphabet i (D.depth b)) :
    (x:ℝ) ≤ 2^b := by
  refine (Nat.cast_le (α:=ℝ) |>.mpr (D.size hx).le).trans ?_
  rw [Nat.cast_pow,← Real.rpow_natCast (2:ℝ),← logb_le_iff_le_rpow (by norm_num)
    (pow_pos (by exact_mod_cast Nat.zero_lt_of_lt D.base) _),logb_pow]
  exact (le_div_iff₀ D.log_pos).mp (Nat.floor_le (div_nonneg (by positivity) D.log_pos.le))

theorem space (g b : ℕ) (i : Sensor) :
    2^((b+g+3)*1) ≤ 2^(D.width g b i) * (D.alphabet i (D.depth b)).card := by
  rw [D.card,mul_one]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have hc : (0:ℝ) < D.counts i := by exact_mod_cast Nat.zero_lt_of_lt (D.good i).1
  apply (strictMonoOn_logb (b:=2) (by norm_num) |>.le_iff_le (by exact Set.mem_Ioi.mpr (by positivity))
    (by exact Set.mem_Ioi.mpr (by positivity))).mp
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,logb_pow,
    show logb 2 2 = 1 by simp]
  push_cast
  have hw : D.rate i * b + (g:ℝ) + 3 + D.gainAt i ≤ D.width g b i := Nat.le_ceil _
  have hh := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((b:ℝ) / logb 2 D.B)) (D.gain_pos i)
  change D.gainAt i * _ < D.gainAt i * ((D.depth b:ℝ)+1) at hh
  rw [mul_div_left_comm] at hh
  unfold rate gainAt at hw
  unfold gainAt at hh
  linarith

theorem width_le (g b : ℕ) (i : Sensor) :
    (D.width g b i : ℝ) ≤ D.rate i * b + (g:ℝ) + 3 + D.gainAt i + 1 := by
  have hp : 0 ≤ D.rate i := D.nonnegative i
  have := D.gain_pos i
  exact (Nat.ceil_lt_add_one (by positivity)).le

end ThreeSensors.Radix.Design

end
