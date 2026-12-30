module

public import Rates.HighFinite
public import Solution.Rounded

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Packing


open Projection MeasureTheory
variable {r B p : ℕ}


def cell (B j : ℕ) (x : ℝ) : ℤ := ⌊(B:ℝ)^j * x⌋
def part (B j : ℕ) (x : ℝ) : ℤ := cell B j x - B * cell B (j-1) x
def carry (B j : ℕ) (x y z : ℝ) := cell B j z - cell B j x - cell B j y

theorem low (B j : ℕ) (x : ℝ) : (cell B j x:ℝ) ≤ (B:ℝ)^j * x :=
  Int.floor_le _
theorem high (B j : ℕ) (x : ℝ) : (B:ℝ)^j * x < cell B j x + (1:ℝ) :=
  Int.lt_floor_add_one _

theorem part_bounds (hB : 0 < B) {j : ℕ} (hj : 0 < j) (x : ℝ) :
    0 ≤ part B j x ∧ part B j x < B := by
  have h : (B:ℝ)^j * x = (B:ℝ) * (B^(j-1) * x) := by
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hj]
  have hb : (0:ℝ) < B := by positivity
  have h₁ : B * cell B (j-1) x ≤ cell B j x := by
    apply Int.le_floor.mpr
    rw [Int.cast_mul,Int.cast_natCast,h]
    exact mul_le_mul_of_nonneg_left (low _ _ _) hb.le
  have h₂ : cell B j x < B * cell B (j-1) x + B := by
    apply Int.cast_lt (R:=ℝ) |>.mp
    push_cast
    have hu := low B j x
    rw [h] at hu
    linarith only [hu,mul_lt_mul_of_pos_left (high B (j-1) x) hb]
  unfold part
  omega

theorem carry_bounds (B j : ℕ) {x y z : ℝ} (h : x+y = z) :
    0 ≤ carry B j x y z ∧ carry B j x y z ≤ 1 := by
  subst z
  have ha : cell B j x + cell B j y ≤ cell B j (x+y) := by
    apply Int.le_floor.mpr
    rw [Int.cast_add,mul_add]
    exact add_le_add (low _ _ _) (low _ _ _)
  have hb : cell B j (x+y) < cell B j x + cell B j y + 2 := by
    apply Int.cast_lt (R:=ℝ) |>.mp
    push_cast
    linarith only [low B j (x+y),high B j x,high B j y]
  unfold carry
  omega

theorem parity_carry (B j : ℕ) {x y z x' y' z' : ℝ} (h : x+y = z) (h' : x'+y' = z')
    (hx : cell B j x % 2 = cell B j x' % 2) (hy : cell B j y % 2 = cell B j y' % 2)
    (hz : cell B j z % 2 = cell B j z' % 2) :
    carry B j x y z = carry B j x' y' z' := by
  have ha := carry_bounds B j h
  have hb := carry_bounds B j h'
  unfold carry at *
  omega

abbrev Table (r : ℕ) := Fin (r+1) → Fin r → ℤ
abbrev Tags (r : ℕ) := Fin (r+1) → Fin r → Fin 2

def record (B : ℕ) (w : Coords r) : Table r := fun j i => cell B j.val (w i)
def tags (v : Table r) : Tags r :=
  fun j i => ⟨(v j i % 2).toNat,by omega⟩
def Share (B : ℕ) (u v : Coords r) :=
  Quantize.round u = Quantize.round v ∧ tags (record B u) = tags (record B v)

theorem record_measurable (B r : ℕ) : Measurable (record (r:=r) B) := by
  exact Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (measurable_const.mul (measurable_pi_apply i)).floor

theorem Share.start {x y : Coords r} (h : Share B x y) (i) :
    cell B 0 (x i) = cell B 0 (y i) := by
  simpa only [cell,pow_zero,one_mul,Quantize.round] using congrFun h.1 i

theorem Share.parity {x y : Coords r} (h : Share B x y) (i) {j : ℕ} (hj : j ≤ r) :
    cell B j (x i) % 2 = cell B j (y i) % 2 := by
  have he := congrArg Fin.val (congrFun (congrFun h.2 (⟨j,by omega⟩ : Fin (r+1))) i)
  simp only [tags,record] at he
  omega

end ThreeSensors.Packing

end
