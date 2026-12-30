module

public import Rates.ShiftLayout

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.BaseSample.Batch

open Shakes FD
variable {M : Model} {q : ℚ} {i j l : Sensor} (o : Order3 i j l) (X : Batch M q i j l)

variable (h : M.Exception q)

def layoutAB : (Batch.first M q o).Layout
    (C:=fun X => X.centers o) (K:=fun X => M.Change q X.m l)
    (q:=q) (m:=fun X => X.m) o (fun X => X.P o) (fun X => X.Q o) := by
  unfold Batch.first
  refine realize (Ω:=Batch M q i j l) (K:=fun X => X.shifts o) (C:=fun X => X.centers o)
    (fun X => X.toBaseSample) _ (fun X => X.fee o) _ _ (m:=fun X => X.m) (q:=q) o
    (fun X => X.E₁ o) (fun X => X.loca o) (fun X => X.locb o)
    (fun X c => X.x c.1 + sndMove o X.n c.2) ?_
    (fun X => (X.fee_bounds o).2.2.2.2) (fun X => X.read_a o h) (fun X => X.read_b o h)
  intro X x
  exact (congrArg (X.x x.1 + ·) (add_comm _ _)).trans (add_assoc _ _ _).symm
  
def layoutAC : (Batch.second M q o).Layout
    (C:=fun X => X.centers o) (K:=fun X => M.Change q X.m j)
    (q:=q) (m:=fun X => X.m) o.flip (fun X => X.P o) (fun X => X.W o) := by
  unfold Batch.second
  refine realize (Ω:=Batch M q i j l) (K:=fun X => X.shifts o) (C:=fun X => X.centers o)
    (fun X => X.toBaseSample) _ (fun X => X.fee o) _ _ (m:=fun X => X.m) (q:=q) o.flip
    (fun X => X.E₂ o) (fun X => X.loca o) (fun X => X.locc o)
    (fun X c => X.x c.1 + fstMove o X.n c.2) ?_
    (fun X => (X.fee_bounds o).2.2.2.2) (fun X => X.read_a' o h) (fun X => X.read_c o h)
  intro X x
  exact (congrArg (X.x x.1 + ·) (add_comm _ _)).trans (add_assoc _ _ _).symm
  
def layoutBC : (Batch.third M q o).Layout
    (C:=fun X => X.centers o) (K:=fun X => M.Change q X.m i)
    (q:=q) (m:=fun X => X.m) o.rot (fun X => X.Q o) (fun X => X.W o) := by
  unfold Batch.third
  refine realize (Ω:=Batch M q i j l) (K:=fun X => X.shifts o) (C:=fun X => X.centers o)
    (fun X => X.toBaseSample) _ (fun X => X.fee o) _ _ (m:=fun X => X.m) (q:=q) o.rot
    (fun X => X.E₃ o) (fun X => X.locb o) (fun X => X.locc o)
    (fun X c => X.x c.1 + combine o X.n c.2) ?_
    (fun X => (X.fee_bounds o).2.2.2.2) (fun X => X.read_b' o h) (fun X => X.read_c' o h)
  intro X x
  exact (congrArg (X.x x.1 + ·) (add_comm _ _)).trans (add_assoc _ _ _).symm
  

end ThreeSensors.Model.BaseSample.Batch

end
