module

public import Rates.BatchLaws

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.BaseSample.Batch

open Shakes FD
variable {M : Model} {q : ℚ} {i j l : Sensor} (o : Order3 i j l) (X : Batch M q i j l)


def E₁ : X.spot o ≃ X.centers o × (M.Change q X.m i × M.Change q X.m j) × M.Change q X.m l where
  toFun a := ((a.1,a.2.1),(a.2.2.1,a.2.2.2.1),a.2.2.2.2)
  invFun b := (b.1.1,b.1.2,b.2.1.1,b.2.1.2,b.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def E₂ : X.spot o ≃ X.centers o × (M.Change q X.m i × M.Change q X.m l) × M.Change q X.m j where
  toFun a := ((a.1,a.2.1),(a.2.2.1,a.2.2.2.2),a.2.2.2.1)
  invFun b := (b.1.1,b.1.2,b.2.1.1,b.2.2,b.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def E₃ : X.spot o ≃ X.centers o × (M.Change q X.m j × M.Change q X.m l) × M.Change q X.m i where
  toFun a := ((a.1,a.2.1),(a.2.2.2.1,a.2.2.2.2),a.2.2.1)
  invFun b := (b.1.1,b.1.2,b.2.2,b.2.1.1,b.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def loca (a : X.centers o) (r : M.Change q X.m i) :=
  X.x a.1 + (M.move q o (BoxPoint.val X.n r,0) + sndMove o X.n a.2)
def locb (a : X.centers o) (r : M.Change q X.m j) :=
  X.x a.1 + (M.move q o (0,BoxPoint.val X.n r) + sndMove o X.n a.2)
def locc (a : X.centers o) (r : M.Change q X.m l) :=
  X.x a.1 + (M.move q o.flip (0,BoxPoint.val X.n r) + fstMove o X.n a.2)

@[instance_reducible] def P (a : X.centers o) :=
  Setoid.ker fun r => M.messages X.c (X.loca o a r,X.s) i
@[instance_reducible] def Q (a : X.centers o) :=
  Setoid.ker fun r => M.messages X.c (X.locb o a r,X.s) j
@[instance_reducible] def W (a : X.centers o) :=
  Setoid.ker fun r => M.messages X.c (X.locc o a r,X.s) l

variable (h : M.Exception q) (a : X.spot o)
include h

theorem read_a : M.reading i (X.input (X.u o) a) =
    M.reading i (X.loca o (a.1,a.2.1) a.2.2.1) := by
  rw [input,u,lhs,fstMove,loca,map_add,map_add,map_add,map_add,h.move_i o]

theorem read_b : M.reading j (X.input (X.u o) a) =
    M.reading j (X.locb o (a.1,a.2.1) a.2.2.2.1) := by
  rw [input,u,lhs,fstMove,locb,map_add,map_add,map_add,map_add,h.move_j o]

theorem read_c : M.reading l (X.input (X.v o) a) =
    M.reading l (X.locc o (a.1,a.2.1) a.2.2.2.2) := by
  rw [input,v,rhs,sndMove,locc,map_add,map_add,map_add,map_add,h.move_j o.flip]

theorem read_a' : M.reading i (X.input (X.v o) a) =
    M.reading i (X.loca o (a.1,a.2.1) a.2.2.1) := by
  rw [← X.read_a o h,input,input,map_add,map_add]
  exact congrArg _ (common_i o _ _ h)

theorem read_b' : M.reading j (X.input (X.z o) a) =
    M.reading j (X.locb o (a.1,a.2.1) a.2.2.2.1) := by
  rw [← X.read_b o h,input,input,map_add,map_add]
  exact congrArg _ (common_j o _ _ h)

theorem read_c' : M.reading l (X.input (X.z o) a) =
    M.reading l (X.locc o (a.1,a.2.1) a.2.2.2.2) := by
  rw [← X.read_c o h,input,input,map_add,map_add]
  exact congrArg _ (common_l o _ _ h)

end ThreeSensors.Model.BaseSample.Batch

end
