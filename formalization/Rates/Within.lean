module

public import Rates.EquivAllow
public import Rates.Reconstruct

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Frame


open FD
variable {Ω : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : Frame Ω V} {P Q L : D.Label} {A B : Submodule ℝ V}

def cond (P Q : D.Label) := fun t => h (P t) (Q t)

structure Within (D : Frame Ω V) (A : Submodule ℝ V) (L : D.Label) : Prop where
  near : Allow D.w (cond (D.view A) L) 0
  dense : Allow D.w (fun t => D.fine t * dimR A) (cond (D.view ⊥) L)

theorem residual (D : Frame Ω V) (A : Submodule ℝ V) :
    Allow D.w (D.info (D.view ⊥) A) (fun t => D.fine t * dimR A) := by
  refine (((D.view_upper ⊥).add (D.view_lower A)).add
    (D.mono_view (show ⊥ ≤ A from bot_le))).imp fun t => ?_
  simp only [dimR_bot,Pi.zero_apply,info]
  rw [h,h,inf_comm (D.view A t)]
  linarith

theorem Within.cond_info (hL : D.Within A L) (hp : Allow D.w (D.info P ⊥) 0) :
    Alike D.w (cond P L) (D.info P A) := by
  constructor
  · refine hL.near.imp fun t => ?_
    rw [Pi.zero_apply]
    unfold info cond
    linarith [h_pass (P t) (D.view A t) (L t)]
  refine (((hL.near.add hp).add hL.dense).add (D.residual A)).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold info cond
  linarith [h_mix (P t) (D.view A t) (D.view ⊥ t) (L t)]

theorem Within.mark (hL : D.Within A L)
    (hn : Allow D.w (cond (D.view B) (fun t => Q t ⊓ L t)) 0)
    (hu : Allow D.w (cond Q L) (fun t => D.fine t * (dimR A - dimR B))) :
    D.Within B (fun t => Q t ⊓ L t) ∧
      Alike D.w (cond Q L) (fun t => D.fine t * (dimR A - dimR B)) := by
  refine ⟨⟨hn,?_⟩,hu,?_⟩
  · refine (hL.dense.add hu).imp fun t => ?_
    unfold cond
    linarith [h_triangle (D.view ⊥ t) (Q t) (L t)]
  refine ((hL.dense.add hn).add (D.residual B)).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold cond info
  linarith [h_triangle (D.view ⊥ t) (Q t) (L t),
    h_pass (D.view ⊥ t) (D.view B t) (Q t ⊓ L t)]

theorem Within.change (hL : D.Within A L) (hp : Allow D.w (D.info P ⊥) 0)
    (hn : Allow D.w (cond (D.view B) (fun t => Q t ⊓ L t)) 0)
    (hu : Allow D.w (cond Q L) (fun t => D.fine t * (dimR A - dimR B))) :
    Alike D.w (cond Q (fun t => P t ⊓ L t)) (fun t =>
      D.fine t * (dimR A - dimR B) - (D.info P A t - D.info P B t)) := by
  obtain ⟨hc,hq⟩ := hL.mark hn hu
  refine (hq.sub ((hL.cond_info hp).sub (hc.cond_info hp))).imp fun t => ?_
  unfold cond
  linarith [h_compare (Q t) (P t) (L t)]

end ThreeSensors.Frame

end
