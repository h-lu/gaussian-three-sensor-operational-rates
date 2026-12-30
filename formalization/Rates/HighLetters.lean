module

public import Rates.Order
public import Solution.Average
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


/-- The first projection distinguishes the even symbols 0,2,...,126 and the
odd symbols -1,1,...,127. The second recovers the bit sum given this symbol. -/
abbrev Digit := Fin 64
abbrev Symbol := Digit ⊕ Fin 65
abbrev SumBit := Option Bool
abbrev Letter := Bool × Bool × Digit

def bit (a : Bool) : ℤ := if a then 1 else 0
def side (a b : Bool) (w : Digit) : Symbol :=
  if a = b then .inl w else .inr (if a then w.succ else w.castSucc)
def target (a b : Bool) : SumBit := if a = b then some a else none

def symVal : Symbol → ℤ
  | .inl w => 2*w.val
  | .inr w => 2*w.val - 1
def sumVal : SumBit → ℤ
  | none => 1
  | some b => 2*bit b

theorem side_value (a b : Bool) (w : Digit) :
    symVal (side a b w) = bit a - bit b + 2*w.val := by
  cases a <;> cases b <;> simp [side,symVal,bit] <;> omega

theorem target_value (a b : Bool) : sumVal (target a b) = bit a + bit b := by
  cases a <;> cases b <;> norm_num [target,sumVal,bit]

theorem side_inj : Function.Injective symVal := by
  rintro (u|u) (v|v) h
  all_goals simp only [symVal] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  exact congrArg Sum.inr (Fin.ext (by omega))

theorem target_inj : Function.Injective sumVal := by
  rintro (_|a) (_|b) h
  · rfl
  · cases b <;> norm_num [sumVal,bit] at h
  · cases a <;> norm_num [sumVal,bit] at h
  cases a <;> cases b <;> first | rfl | norm_num [sumVal,bit] at h

theorem side_range (s : Symbol) : -1 ≤ symVal s ∧ symVal s ≤ 127 := by
  cases s <;> simp only [symVal] <;> omega
theorem target_range (s : SumBit) : 0 ≤ sumVal s ∧ sumVal s ≤ 2 := by
  rcases s with _ | (_|_) <;> norm_num [sumVal,bit]

/-- Reference masses for likelihood comparison. Their only required properties
are normalization and the pointwise rational score inequalities. -/
def massS : Symbol → ℝ
  | .inl _ => 81 / (100*64)
  | .inr _ => 19 / (100*65)
def massT (s : Symbol) : SumBit → ℝ :=
  match s with
  | .inl _ => fun t => match t with
    | none => 0
    | some false => 983/1000
    | some true => 17/1000
  | .inr _ => fun t => match t with
    | none => 1
    | some _ => 0

theorem massS_nn (s) : 0 ≤ massS s := by cases s <;> norm_num [massS]
theorem massT_nn (s t) : 0 ≤ massT s t := by
  cases s <;> rcases t with _|(_|_) <;> norm_num [massT]
theorem massS_sum : ∑ s, massS s = 1 := by
  rw [Fintype.sum_sum_type]
  norm_num [massS,Digit,Finset.sum_const]
theorem massT_sum (s) : ∑ t, massT s t = 1 := by
  cases s <;> norm_num [Fintype.sum_option,Fintype.sum_bool,massT]

def scoreS (a b : Bool) : ℝ := if a = b then 8.88889 else 18.49609
def scoreT (a b : Bool) : ℝ := if a = b then if a then 1.50299 else 1.00172 else 1

theorem scoreS_pos (a b) : 0 < scoreS a b := by
  cases a <;> cases b <;> norm_num [scoreS]
theorem scoreT_pos (a b) : 0 < scoreT a b := by
  cases a <;> cases b <;> norm_num [scoreT]
theorem scoreS_ok (a b : Bool) (w : Digit) :
    1 ≤ massS (side a b w) * (scoreS a b)^2 := by
  cases a <;> cases b <;> norm_num [massS,side,scoreS]
theorem scoreT_ok (a b : Bool) (w : Digit) :
    1 ≤ massT (side a b w) (target a b) * (scoreT a b)^10 := by
  cases a <;> cases b <;> norm_num [massT,side,target,scoreT]

end ThreeSensors.Projection

end
