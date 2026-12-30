module

public import Rates.Splice

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


variable (q : ℚ) {i j l : Sensor} (o : Order3 i j l)

abbrev Shakes (m : ℕ) (_o : Order3 i j l) :=
  M.Change q m i × M.Change q m j × M.Change q m l

abbrev Copies (m : ℕ) (_o : Order3 i j l) := M.Shakes q m _o × M.Shakes q m _o

namespace Shakes

variable {M q} {m : ℕ} (n : ℕ)

def fstMove (v : M.Shakes q m o) := M.move q o (BoxPoint.val n v.1,BoxPoint.val n v.2.1)
def sndMove (v : M.Shakes q m o) := M.move q o.flip (BoxPoint.val n v.1,BoxPoint.val n v.2.2)
def endMove (v : M.Shakes q m o) := M.move q o.rot (BoxPoint.val n v.2.1,BoxPoint.val n v.2.2)
def combine (v : M.Shakes q m o) := M.splice o.rot (sndMove o n v,fstMove o n v)

def lhs (v : M.Copies q m o) := fstMove o n v.2 + sndMove o n v.1
def rhs (v : M.Copies q m o) := sndMove o n v.2 + fstMove o n v.1
def mid (v : M.Copies q m o) := endMove o n v.2 + combine o n v.1

variable (v : M.Copies q m o)
theorem exchange : rhs o n v = lhs o n v.swap := add_comm _ _

variable (h : M.Exception q)
include h
theorem common_i : M.reading i (rhs o n v) = M.reading i (lhs o n v) := by
  rw [rhs,lhs,map_add,map_add]
  exact congrArg₂ (·+·) (h.move_flip o _ _ _) (h.move_flip o _ _ _).symm

theorem common_j : M.reading j (mid o n v) = M.reading j (lhs o n v) := by
  rw [mid,lhs,map_add,map_add]
  exact congrArg₂ (·+·) (h.move_rotate o _ _ _)
    (h.splice_ok o (BoxPoint.val n v.1.1) (BoxPoint.val n v.1.2.1) (BoxPoint.val n v.1.2.2)).1

theorem common_l : M.reading l (mid o n v) = M.reading l (rhs o n v) := by
  rw [mid,rhs,map_add,map_add]
  exact congrArg₂ (·+·) (h.move_last o _ _ _)
    (h.splice_ok o (BoxPoint.val n v.1.1) (BoxPoint.val n v.1.2.1) (BoxPoint.val n v.1.2.2)).2

end Shakes

namespace BaseSample
open Shakes
variable {M q}
-- The volume loss from shrinking a mesh is charged once, independently of n.
structure Batch (M : Model) (q : ℚ) (i j l : Sensor) extends BaseSample M where
  m : ℕ
  size : m ≤ n

variable (X : Batch M q i j l)

namespace Batch
abbrev shifts := M.Copies q X.m o
abbrev centers := X.I × M.Shakes q X.m o
abbrev spot := X.I × X.shifts o
def u := lhs (M:=M) (q:=q) (m:=X.m) o X.n
def v := rhs (M:=M) (q:=q) (m:=X.m) o X.n
def z := mid (M:=M) (q:=q) (m:=X.m) o X.n

def baseFee := X.δ + gridFee M.X + ((X.n:ℝ) - X.m)
def fee := X.baseFee + X.charge (X.u o) + X.charge (X.v o) + X.charge (X.z o)

theorem gap_nonneg : 0 ≤ (X.n:ℝ) - X.m := sub_nonneg.mpr (by exact_mod_cast X.size)

theorem fee_bounds :
    X.charge (X.u o) ≤ X.fee o ∧ X.charge (X.v o) ≤ X.fee o ∧ X.charge (X.z o) ≤ X.fee o ∧
    X.δ + gridFee M.X ≤ X.fee o ∧ (X.n:ℝ) - X.m ≤ X.fee o := by
  unfold fee baseFee
  have h₁ := X.charge_pos (X.u o)
  have h₂ := X.charge_pos (X.v o)
  have h₃ := X.charge_pos (X.z o)
  have h₄ := X.gap_nonneg
  have h₅ := gridFee_pos M.X
  have h₆ := X.hδ
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

variable (M q)
def first := shiftedRun (fun X : Batch M q i j l => X.toBaseSample)
  (fun X => X.u o) (fun X => X.fee o) (fun X => (X.fee_bounds o).1) (fun X => (X.fee_bounds o).2.2.2.1)
def second := shiftedRun (fun X : Batch M q i j l => X.toBaseSample)
  (fun X => X.v o) (fun X => X.fee o) (fun X => (X.fee_bounds o).2.1) (fun X => (X.fee_bounds o).2.2.2.1)
def third := shiftedRun (fun X : Batch M q i j l => X.toBaseSample)
  (fun X => X.z o) (fun X => X.fee o) (fun X => (X.fee_bounds o).2.2.1) (fun X => (X.fee_bounds o).2.2.2.1)
end Batch
end BaseSample

end ThreeSensors.Model

end
