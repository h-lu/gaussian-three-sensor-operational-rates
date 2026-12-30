module

public import Rates.ThreeLayouts

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.BaseSample.Batch

open Shakes FD
variable {M : Model} {q : ℚ} {i j l : Sensor} (o : Order3 i j l) (X : Batch M q i j l)


variable (h : M.Exception q) (hm : M.Valid)
include h hm
theorem gain {η : ℝ} (he : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ Allow (fun X : Batch M q i j l => X.fee o) (first M q o).saving
      (fun t => D * (first M q o).slack q i t + η * (first M q o).slack q j t) :=
  FiniteRun.coupled_saving (layoutAB o h) (layoutAC o h) (layoutBC o h) h hm
    (Eq.refl (fun X : Batch M q i j l => X.fee o)) (Eq.refl (fun X : Batch M q i j l => X.n)) (same o M q i)
    (Eq.refl (fun X : Batch M q i j l => X.fee o)) (Eq.refl (fun X : Batch M q i j l => X.n))
    (Eq.refl (fun X : Batch M q i j l => X.b * Real.log 2)) (local_j o h) (local_l o h) he

end ThreeSensors.Model.BaseSample.Batch

end
