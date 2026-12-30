module

public import Rates.SmallProduct

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

open Quantize

abbrev Point (X Y Z : Type) := (X × Y) × Z
abbrev Words := (Word × Word) × Word
abbrev Entry (m : ℕ) (Z : Type) := Coords m × Z

def integral {d : ℕ} (x : Coords d) : Prop := ∀ i, ∃ z : ℤ, x i = z

namespace integral
variable {d : ℕ} {x y : Coords d}

theorem eq (hx : integral x) : real (round x) = x := by
  funext i
  obtain ⟨z,hz⟩ := hx i
  simp [real,Quantize.round,hz]

theorem add (hx : integral x) (hy : integral y) : integral (x+y) := by
  intro i
  obtain ⟨z,hz⟩ := hx i
  obtain ⟨w,hw⟩ := hy i
  exact ⟨z+w,by simp [hz,hw]⟩

theorem sub (hx : integral x) (hy : integral y) : integral (x-y) := by
  intro i
  obtain ⟨z,hz⟩ := hx i
  obtain ⟨w,hw⟩ := hy i
  exact ⟨z-w,by simp [hz,hw]⟩

theorem zero (hx : integral x) (h : ‖x‖ < 1) : x = 0 := by
  funext i
  obtain ⟨z,hz⟩ := hx i
  have hh := (norm_le_pi_norm x i).trans_lt h
  rw [Real.norm_eq_abs,hz] at hh
  have h1 : |z| < 1 := by exact_mod_cast hh
  rw [abs_lt] at h1
  rw [hz,show z = 0 by omega]
  simp

theorem one (hx : integral x) (h : x ≠ 0) : 1 ≤ ‖x‖ :=
  le_of_not_gt fun hh => h (hx.zero hh)
end integral

structure Board (X Y Z : Type) (m d k : ℕ) where
  a : X → Coords m
  b : Y → Coords m
  intA : ∀ x, integral (a x)
  intB : ∀ y, integral (b y)
  u : X → Coords d
  v : Y → Coords d
  w : Z → Coords d
  F : X → Word
  G : Y → Word
  J : Entry m Z → Word
  predict : Words → Coords d
  tail : Coords m →ₗ[ℝ] Coords k
  first : ∀ x x', a x = a x' → x ≠ x' → 16 ≤ ‖u x - u x'‖
  second : ∀ y y', b y = b y' → y ≠ y' → 16 ≤ ‖v y - v y'‖
  third : ∀ z z', z ≠ z' → 16 ≤ ‖w z - w z'‖
  cross : ∀ x y z x' y' z', a x - b y = a x' - b y' →
    16 * ‖a x - a x'‖ ≤ max ‖(u x - u x') - (v y - v y')‖
      ‖(u x + v y + w z) - (u x' + v y' + w z')‖
  distinguish : ∀ x y z x' y' z', 16 * ‖(a x - b y) - (a x' - b y')‖ ≤
    max ‖(u x + v y + w z) - (u x' + v y' + w z')‖
      ‖tail (a x - b y) - tail (a x' - b y')‖

namespace Board
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)
def sides (p : X × Y) := (P.F p.1,P.G p.2)
def diff (p : X × Y) := P.a p.1 - P.b p.2
def entry (t : Point X Y Z) : Entry m Z := (P.a t.1.1 + P.b t.1.2,t.2)
def output (t : Point X Y Z) := P.u t.1.1 + P.v t.1.2 + P.w t.2
def words (t : Point X Y Z) : Words := (P.sides t.1,P.J (P.entry t))
def marks (t : Point X Y Z) := (P.diff t.1,round (P.output t))
def label (t : Point X Y Z) := (P.words t,P.marks t)
def loss (t : Point X Y Z) := ‖P.output t - P.predict (P.words t)‖^2
theorem loss_nn (t) : 0 ≤ P.loss t := sq_nonneg _

variable {p t : Point X Y Z}

theorem common_error (e : P.words p = P.words t) :
    ‖P.output p - P.output t‖^2 ≤ 2 * (P.loss p + P.loss t) := by
  let W := P.predict (P.words t)
  have ht : ‖P.output p - P.output t‖ ≤ ‖P.output p - W‖ + ‖P.output t - W‖ := by
    exact (congrArg norm (sub_sub_sub_cancel_right (P.output p) (P.output t) W)).symm.le.trans
      (norm_sub_le _ _)
  unfold loss
  rw [e]
  nlinarith [sq_nonneg (‖P.output p - W‖ - ‖P.output t - W‖),norm_nonneg (P.output p - P.output t)]

theorem far {S : ℝ} (hs : 1 ≤ S)
    (he : P.label p = P.label t) (h : S ≤ ‖P.a p.1.1 - P.a t.1.1‖) :
    16 * S ≤ ‖(P.u p.1.1 - P.u t.1.1) - (P.v p.1.2 - P.v t.1.2)‖ := by
  have hh := congrArg Prod.snd he
  have hd : P.diff p.1 = P.diff t.1 := congrArg Prod.fst hh
  have hw := round_close (x:=P.output p) (y:=P.output t) (congrArg Prod.snd hh)
  have hy := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16)).trans
    (P.cross _ _ p.2 _ _ t.2 hd)
  rcases le_max_iff.mp hy with h₁ | h₁
  · exact h₁
  change 16*S ≤ ‖P.output p - P.output t‖ at h₁
  linarith

end Board

end ThreeSensors.Cross

end
