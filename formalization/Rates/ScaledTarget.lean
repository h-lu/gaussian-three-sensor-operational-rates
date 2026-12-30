module

public import Rates.Stimuli

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Scale


open Cross FD Real
variable {M : Model} {σ : Equiv.Perm Sensor} {T : M.TestBasis σ} (D : T.Scale)


variable {l : ℕ}
def leftV (x : SideAt M σ l 0) := D.Q (T.B (val x) + T.localMap 0 (num x.2))
def rightV (y : SideAt M σ l 1) := D.Q (-T.B (val y) + T.localMap 1 (num y.2))
def endV (z : Piece M σ l 2) := D.Q (T.localMap 2 (num z))
def out (p : Index M σ l) := D.leftV p.1.1 + D.rightV p.1.2 + D.endV p.2

theorem out_eq (p : Index M σ l) : D.out p = D.Q (M.F (T.stim p)) := by
  rw [out,leftV,rightV,endV,T.stim_eq,T.U_eq,diff,map_sub,← map_add,← map_add]
  apply congrArg D.Q
  change T.B (val p.1.1) + T.localMap 0 (num p.1.1.2) +
    (-T.B (val p.1.2) + T.localMap 1 (num p.1.2.2)) + T.localMap 2 (num p.2) =
    T.B (val p.1.1) - T.B (val p.1.2) +
    (T.localMap 0 (num p.1.1.2) + T.localMap 1 (num p.1.2.2) + T.localMap 2 (num p.2))
  abel

theorem out_delta (p t : Index M σ l) :
    D.out p - D.out t = D.Q (T.sumMap (diff p - diff t,locals p - locals t)) := by
  rw [D.out_eq,D.out_eq,T.stim_eq,T.stim_eq,← map_sub,add_sub_add_comm,← map_sub,← map_sub]
  rfl

theorem first_sep (x y : SideAt M σ l 0) (h : val x = val y) (hne : x ≠ y) :
    16 ≤ ‖D.leftV x - D.leftV y‖ := by
  rw [leftV,leftV,h,← map_sub,add_sub_add_left_eq_sub,← map_sub]
  have hh : x.2 ≠ y.2 := fun e => hne (Prod.ext (num_inj h) e)
  exact le_trans (by linarith only [num_apart hh]) (D.single 0 (num x.2 - num y.2))

theorem second_sep (x y : SideAt M σ l 1) (h : val x = val y) (hne : x ≠ y) :
    16 ≤ ‖D.rightV x - D.rightV y‖ := by
  rw [rightV,rightV,h,← map_sub,add_sub_add_left_eq_sub,← map_sub]
  have hh : x.2 ≠ y.2 := fun e => hne (Prod.ext (num_inj h) e)
  exact le_trans (by linarith only [num_apart hh]) (D.single 1 (num x.2 - num y.2))

theorem third_sep (x y : Piece M σ l 2) (h : x ≠ y) :
    16 ≤ ‖D.endV x - D.endV y‖ := by
  rw [endV,endV,← map_sub,← map_sub]
  exact le_trans (by linarith only [num_apart h]) (D.single 2 (num x - num y))

theorem exchange_sep (p t : Index M σ l) (h : diff p = diff t) :
    16 * ‖val p.1.1 - val t.1.1‖ ≤
      max ‖(D.leftV p.1.1 - D.leftV t.1.1) - (D.rightV p.1.2 - D.rightV t.1.2)‖
        ‖D.out p - D.out t‖ := by
  have he : val p.1.1 - val t.1.1 = val p.1.2 - val t.1.2 := by
    unfold diff at h
    linear_combination (norm := abel) h
  have hu : D.out p - D.out t = D.Q (T.U (locals p - locals t)) := by
    rw [D.out_delta,h,sub_self]
    change D.Q (T.B 0 + T.U _) = _
    rw [map_zero,zero_add];rfl
  rw [hu]
  apply le_trans (D.exchange _ (locals p - locals t))
  refine le_of_eq (congrArg (fun a => max ‖a‖ _) ?_)
  rw [leftV,leftV,rightV,rightV,← map_sub,← map_sub,← map_sub]
  apply congrArg D.Q
  change (2:ℝ) • T.B (val p.1.1 - val t.1.1) + (T.localMap 0 (num p.1.1.2 - num t.1.1.2) -
      T.localMap 1 (num p.1.2.2 - num t.1.2.2)) = _
  have hg := congrArg T.B he
  rw [map_sub,map_sub] at hg
  rw [two_smul,map_sub,map_sub,map_sub]
  linear_combination (norm := abel) hg

end ThreeSensors.Model.TestBasis.Scale

end
