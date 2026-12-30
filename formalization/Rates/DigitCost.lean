module

public import Rates.DigitBound
public import Rates.DigitPacket

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor.Channels


open Projection MeasureTheory
variable {M : Model} {q : ℚ} {r : ℕ} {C : M.CycleFactor q r} (U : C.Channels)


def projectRate : Triple := fun i =>
  if i = U.σ 2 then 7091 / 67090 else 63541 / 67090

theorem project_nonneg : 0 ≤ U.projectRate := by
  intro i
  change 0 ≤ (if i = U.σ 2 then _ else _ : ℝ)
  split <;> norm_num

theorem project_total : (∑ i, U.projectRate i) < 2 := by
  have o := Order3.of_perm U.σ
  rw [o.sum]
  norm_num [projectRate,o.il,o.jl]

def width (t : ℕ) (i : Sensor) :=
  if i = U.σ 2 then longWidth r t else bitWidth r t

theorem width_le (t : ℕ) (i : Sensor) :
    (U.width t i:ℝ) ≤ U.projectRate i * (↑(depth t*r):ℝ) + 3*r + 2 := by
  unfold width projectRate longWidth bitWidth depth
  split <;> push_cast <;> linarith

def pull (c : Sensor → LocalCode (Coords r)) : M.Codes := fun i =>
  (c i).pull (U.f i) (U.f i).continuous_of_finiteDimensional.measurable

theorem packet_cost (hm : M.Valid) :
    ∃ H : ℝ, ∀ (t : ℕ) (c : Sensor → LocalCode (Coords r)),
      (∀ i x, ((c i |>.send x).length : ℝ) ≤
        U.width t i + (r:ℝ)*(r+1) + 1 + (r+1:ℝ)*(‖x‖+3)) →
      M.Budget (U.pull c) (linearBudget U.projectRate (↑(depth t*r):ℝ) H) := by
  let := hm.prob
  let g (i) (ω : M.Trial) := (r+1:ℝ) * (‖U.coord i ω.1‖+3)
  have hi (i) : Integrable (g i) M.law :=
    ((((U.coord i).toContinuousLinearMap.integrable_comp hm.2.2.1).norm.comp_fst seedLaw).add
      (integrable_const (3:ℝ))).const_mul _
  obtain ⟨H,hH⟩ := Finite.bddAbove_range fun i => ∫ ω, g i ω ∂M.law
  refine ⟨3*r+2+(r:ℝ)*(r+1)+1+H,fun t c hc => ?_⟩
  have hb (i) := bound_bits (M:=M) (c:=M.policy (U.pull c)) (i:=i)
    (R:=(U.width t i:ℝ)+r*(r+1:ℝ)+1) (hi i) fun ω => hc i (U.coord i ω.1)
  refine ⟨fun i => (hb i).1,fun i => (hb i).2.trans ?_⟩
  have hh : (∫ ω, g i ω ∂M.law) ≤ H := hH (Set.mem_range_self i)
  unfold linearBudget
  linarith only [U.width_le t i,hh]

end ThreeSensors.Model.CycleFactor.Channels

end
