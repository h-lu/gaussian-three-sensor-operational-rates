module

public import Rates.DigitMesh

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Packing


open Projection MeasureTheory
variable {r B p : ℕ}


abbrev Input (r : ℕ) := Projection.Point (Coords r)

variable {u v : Input r}

structure Same (B : ℕ) (u v : Input r) : Prop where
  src : u.1.1 + u.1.2 = u.2
  dst : v.1.1 + v.1.2 = v.2
  fst : Share B u.1.1 v.1.1
  snd : Share B u.1.2 v.1.2
  endp : Share B u.2 v.2

variable (h : Same B u v)

include h in
theorem Same.gap_cell (i : Fin r) {j : ℕ} (hj : j ≤ r) :
    cell B j (u.1.1 i) - cell B j (v.1.1 i) +
    (cell B j (u.1.2 i) - cell B j (v.1.2 i)) =
    cell B j (u.2 i) - cell B j (v.2 i) := by
  have he := parity_carry B j (show u.1.1 i + u.1.2 i = u.2 i from congrFun h.src i)
    (show v.1.1 i + v.1.2 i = v.2 i from congrFun h.dst i)
    (h.fst.parity i hj) (h.snd.parity i hj) (h.endp.parity i hj)
  unfold carry at he
  omega

include h in
theorem Same.gap_part (i : Fin r) {j : ℕ} (hj : j ≤ r) :
    part B j (u.1.1 i) - part B j (v.1.1 i) +
      (part B j (u.1.2 i) - part B j (v.1.2 i)) =
      part B j (u.2 i) - part B j (v.2 i) := by
  unfold part
  linear_combination h.gap_cell i hj - (B:ℤ) * h.gap_cell i ((Nat.sub_le j 1).trans hj)

def last (B p : ℕ) (w : Coords r) : GroupAt r p :=
  fun i => (part B r (w i) : ZMod p)
def atLast (B p : ℕ) (u : Input r) : Projection.Point (GroupAt r p) :=
  ((last B p u.1.1,last B p u.1.2),last B p u.2)

include h in
theorem Same.last_gap (p : ℕ) : gap (atLast B p u) = gap (atLast B p v) := by
  funext i
  simp only [gap,atLast,last,Pi.sub_apply,Pi.add_apply,← Int.cast_add,← Int.cast_sub]
  exact congrArg (Int.cast : ℤ → ZMod p) (by have := h.gap_part i (le_refl r);omega)

def EqualAt (B j : ℕ) (u v : Input r) (i : Fin r) :=
  cell B j (u.1.1 i) - cell B j (u.1.2 i) = cell B j (v.1.1 i) - cell B j (v.1.2 i)

theorem EqualAt.next (i : Fin r) {j : ℕ} (he : EqualAt B (j-1) u v i)
    (hd : part B j (u.1.1 i) - part B j (u.1.2 i) =
      part B j (v.1.1 i) - part B j (v.1.2 i)) : EqualAt B j u v i := by
  unfold EqualAt at *
  unfold part at hd
  linear_combination hd + (B:ℤ) * he

theorem last_exact (hB : 0 < B) (hr : 0 < r) (hp : 4*B < p)
    (hc : ∀ i, EqualAt B (r-1) u v i)
    (he : demand (atLast B p u) = demand (atLast B p v)) : ∀ i, EqualAt B r u v i := by
  intro i
  apply EqualAt.next i (hc i)
  have ha := congrFun he i
  simp only [demand,atLast,last,Pi.sub_apply,← Int.cast_sub] at ha
  have h₁ := part_bounds hB hr (u.1.1 i)
  have h₂ := part_bounds hB hr (u.1.2 i)
  have h₃ := part_bounds hB hr (v.1.1 i)
  have h₄ := part_bounds hB hr (v.1.2 i)
  exact cast_close ha (by omega) (by omega)

theorem close_at {j : ℕ} (h : ∀ i, EqualAt B j u v i) :
    (B:ℝ)^j * ‖demand u - demand v‖ ≤ 2 := by
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (B:ℝ)^j),← norm_smul]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  simp only [Pi.smul_apply,smul_eq_mul,demand,Pi.sub_apply,Real.norm_eq_abs]
  have he := congrArg (Int.cast : ℤ → ℝ) (h i)
  rw [Int.cast_sub,Int.cast_sub] at he
  rw [abs_le]
  constructor <;> linarith only [he,low B j (u.1.1 i),low B j (u.1.2 i),low B j (v.1.1 i),
    low B j (v.1.2 i),high B j (u.1.1 i),high B j (u.1.2 i),high B j (v.1.1 i),high B j (v.1.2 i)]

end ThreeSensors.Packing

end
