module

public import Rates.ShiftLaws

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.BaseSample.Batch

open Shakes FD
variable {M : Model} {q : ℚ} {i j l : Sensor} (o : Order3 i j l) (X : Batch M q i j l)


def turn : X.spot o ≃ X.spot o :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

theorem input_v (a : X.spot o) : X.input (X.v o) a = X.input (X.u o) (X.turn o a) := by
  unfold input v u
  rw [exchange]
  rfl

theorem same (M : Model) (q : ℚ) (k : Sensor) :
    (second M q o).slack q k = (first M q o).slack q k := by
  unfold second first
  exact shift_slack _ _ _ _ _ _ _ (fun X => X.turn o) (fun X => X.input_v o) q k

theorem local_third (k : Sensor) (e : ∀ X : Batch M q i j l, X.spot o ≃ X.spot o)
    (he : ∀ (X : Batch M q i j l) a,
      M.reading k (X.input (X.z o) a) = M.reading k (X.input (X.u o) (e X a))) :
    (third M q o).SameLocal (first M q o) k := by
  unfold first third
  exact shift_local _ _ _ _ _ _ _ e k he

variable (h : M.Exception q)
include h
theorem local_j : (third M q o).SameLocal (first M q o) j := by
  apply local_third o _ (fun X => Equiv.refl _)
  intro X a
  change M.reading j (X.input (X.z o) a) = M.reading j (X.input (X.u o) a)
  rw [input,input,map_add,map_add]
  exact congrArg _ (common_j o _ _ h)

theorem local_l : (third M q o).SameLocal (first M q o) l := by
  apply local_third o _ (fun X => X.turn o)
  intro X a
  rw [← X.input_v o,input,input,map_add,map_add]
  exact congrArg _ (common_l o _ _ h)


end ThreeSensors.Model.BaseSample.Batch

end
