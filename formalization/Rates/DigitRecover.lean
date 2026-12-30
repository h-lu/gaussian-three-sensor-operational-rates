module

public import Rates.DigitPack

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Packing


open Projection MeasureTheory
variable {r B p : ℕ}


variable [NeZero r] {u v : Input r}
def stored (B : ℕ) (u : Input r) := store B u.1.1 - store B u.1.2

@[simp] theorem stored_zero (B : ℕ) (u : Input r) : stored B u 0 = 0 := by
  simp [stored]

def Matched (B : ℕ) (u v : Input r) := ∀ i,
  word B u.1.1 i - word B u.1.2 i = word B v.1.1 i - word B v.1.2 i

theorem exact_match (hB : 0 < B)
    (h : 4 * (B:ℝ)^r * ‖stored B u - stored B v‖ < 1) : Matched B u v := by
  intro i
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (stored B u - stored B v) i) (by positivity)) h
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ 4*(B:ℝ)^r),← norm_mul,Real.norm_eq_abs] at ht
  simp only [stored,Pi.sub_apply,mul_sub,store_word hB,← Int.cast_sub] at ht
  let z := word B u.1.1 i - word B u.1.2 i - (word B v.1.1 i - word B v.1.2 i)
  have hv : |z| < 1 := by exact_mod_cast ht
  change _ = _
  have hz : z = 0 := by rw [abs_lt] at hv;omega
  exact sub_eq_zero.mp hz

theorem Matched.stored_eq (h : Matched B u v) : stored B u = stored B v := by
  funext i
  simp only [stored,Pi.sub_apply,store,← sub_div,← Int.cast_sub,h i]

theorem Matched.split (h : Matched B u v) (hB : 0 < B) {i : Fin r} (hi : i ≠ 0) :
    EqualAt B (r-1) u v i ∧
    part B i.val (u.1.1 0) - part B i.val (u.1.2 0) =
    part B i.val (v.1.1 0) - part B i.val (v.1.2 0) := by
  have hp : 0 < i.val := Nat.pos_of_ne_zero fun e => hi (Fin.ext e)
  have h₁ := part_bounds hB hp (u.1.1 0)
  have h₂ := part_bounds hB hp (u.1.2 0)
  have h₃ := part_bounds hB hp (v.1.1 0)
  have h₄ := part_bounds hB hp (v.1.2 0)
  let a := cell B (r-1) (u.1.1 i) - cell B (r-1) (u.1.2 i)
  let b := cell B (r-1) (v.1.1 i) - cell B (r-1) (v.1.2 i)
  have he : 4*(B:ℤ)*(a-b) =
      part B i.val (v.1.1 0) - part B i.val (v.1.2 0) -
      (part B i.val (u.1.1 0) - part B i.val (u.1.2 0)) := by
    have hm := h i
    simp only [word,hi,ite_false] at hm
    unfold a b
    linear_combination hm
  have hab : a = b := by
    have hl : -(4*(B:ℤ)) < 4*(B:ℤ)*(a-b) ∧ 4*(B:ℤ)*(a-b) < 4*B := by omega
    have hb : (0:ℤ) < 4*B := by positivity
    rcases lt_trichotomy a b with hs|hs|hs
    · have ht := mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega) hb.le
      rw [mul_neg_one] at ht
      omega
    · exact hs
    have ht := mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega) hb.le
    rw [mul_one] at ht
    omega
  rw [hab,sub_self,mul_zero] at he
  exact ⟨hab,by omega⟩

theorem Same.coarse (h : Same B u v) (hB : 0 < B) (hm : Matched B u v) :
    ∀ i, EqualAt B (r-1) u v i := by
  intro i
  by_cases hi : i = 0
  · subst i
    have hh (j : ℕ) (hj : j < r) : EqualAt B j u v 0 := by
      induction j with
      | zero => rw [EqualAt,h.fst.start,h.snd.start]
      | succ j ih =>
        have hs : (⟨j+1,hj⟩ : Fin r) ≠ 0 := by intro e;have := congrArg Fin.val e;simp at this
        exact EqualAt.next 0 (ih (by omega)) (hm.split hB hs).2
    exact hh (r-1) (by have := NeZero.pos r;omega)
  exact (hm.split hB hi).1

end ThreeSensors.Packing

end
