module

public import Rates.DigitCarries

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Packing


open Projection MeasureTheory
variable {r B p : ℕ}


variable [NeZero r]

/-- Keep all the coarse coordinates except the first. Its j-th digit is stored
at the bottom of coordinate j, with a factor four between the two parts. -/
def word (B : ℕ) (w : Coords r) (i : Fin r) : ℤ := if i = 0 then 0 else
  4*B * cell B (r-1) (w i) + part B i.val (w 0)

def store (B : ℕ) (w : Coords r) : Coords r :=
  fun i => (word B w i:ℝ) / (4*(B:ℝ)^r)

@[simp] theorem store_zero (B : ℕ) (w : Coords r) : store B w 0 = 0 := by
  simp [store,word]

theorem store_word (hB : 0 < B) (w : Coords r) (i : Fin r) :
    (4*(B:ℝ)^r) * store B w i = (word B w i:ℝ) :=
  mul_div_cancel₀ _ (by positivity)

theorem store_measurable (B r : ℕ) [NeZero r] :
    Measurable (store B : Coords r → Coords r) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i = 0
  · simp only [hi,store_zero];exact measurable_const
  simp only [store,word,hi,ite_false,part,cell]
  fun_prop

theorem store_close (hB : 0 < B) (w : Coords r) (i : Fin r) (hi : i ≠ 0) :
    |store B w i - w i| ≤ 1 := by
  have hr : 0 < r := NeZero.pos r
  have ht : 0 < i.val := Nat.pos_of_ne_zero fun e => hi (Fin.ext e)
  have h₁ : 0 ≤ (part B i.val (w 0):ℝ) := by exact_mod_cast (part_bounds hB ht _).1
  have h₂ : (part B i.val (w 0):ℝ) < B := by exact_mod_cast (part_bounds hB ht _).2
  have h₃ := mul_le_mul_of_nonneg_left (low B (r-1) (w i)) (Nat.cast_nonneg (α:=ℝ) B)
  have h₄ := mul_lt_mul_of_pos_left (high B (r-1) (w i)) (by positivity : 0 < (B:ℝ))
  have he : (B:ℝ) * (B^(r-1)* w i) = (B:ℝ)^r*w i := by
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hr]
  rw [he] at h₃ h₄
  have hw := store_word hB w i
  rw [word,ite_eq_right hi] at hw
  push_cast at hw
  have h₅ : (B:ℝ) ≤ B^r :=
    le_self_pow₀ (by exact_mod_cast hB) hr.ne'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(B:ℝ)^r)
  rw [← abs_of_pos (by positivity : 0 < 4*(B:ℝ)^r),← abs_mul,mul_one,
    abs_of_pos (by positivity : 0 < 4*(B:ℝ)^r),abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hw,h₅]

theorem store_norm (hB : 0 < B) (w : Coords r) : ‖store B w‖ ≤ ‖w‖ + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  by_cases hi : i = 0
  · rw [hi,store_zero,norm_zero];positivity
  have h := norm_le_norm_sub_add (store B w i) (w i)
  have ht := store_close hB w i hi
  rw [← Real.norm_eq_abs] at ht
  linarith only [h,ht,norm_le_pi_norm w i]

variable {u v : Input r}

theorem Same.store_gap (h : Same B u v) :
    store B u.1.1 - store B v.1.1 + (store B u.1.2 - store B v.1.2) =
      store B u.2 - store B v.2 := by
  funext i
  have he : word B u.1.1 i - word B v.1.1 i + (word B u.1.2 i - word B v.1.2 i) =
      word B u.2 i - word B v.2 i := by
    by_cases hi : i = 0
    · simp [word,hi]
    simp only [word,hi,ite_false]
    linear_combination (4*(B:ℤ)) * h.gap_cell i (Nat.sub_le r 1) + h.gap_part 0 i.isLt.le
  simp only [store,Pi.sub_apply,Pi.add_apply,← sub_div,← add_div,← Int.cast_sub,← Int.cast_add,he]

end ThreeSensors.Packing

end
