module

public import Rates.PairHull
public import Rates.Rise

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

open FD
/-- A family of finite experiments with true readings and target on the support.
All allowances carry a single multiplier across the family. -/
structure FiniteRun (M : Model) (Ω : Type*) where
  D : Frame Ω M.X
  msg : Sensor → D.Label
  rate : Sensor → Ω → ℝ
  pay : ∀ i t, FD.H (msg i t) ≤ rate i t
  fixed : ∀ i, Allow D.w (D.info (msg i) (M.reading i).ker) 0
  recover : D.Recover (fun t => ⨅ i, msg i t) M.F

namespace FiniteRun
open FD
variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)


@[instance_reducible] def all : R.D.Label := fun t => ⨅ i, R.msg i t
def joint (A : M.Family) := R.D.info R.all (M.foot A)
def single (i : Sensor) (A : M.Family) := R.D.info (R.msg i) (M.foot A)
def phi (A : M.Family) (t : Ω) := R.D.scale t * dimR A - R.joint A t
def psi (i : Sensor) (A : M.Family) (t : Ω) :=
  R.D.scale t * dimR (M.projS A i) - R.single i A t
def loss (i : Sensor) (A : M.Family) (t : Ω) :=
  R.joint A t - R.joint (A ⊓ M.vanish i) t - R.single i A t
def save (i : Sensor) (t : Ω) := R.D.scale t * M.n i - R.rate i t
def totalSave (t : Ω) := ∑ i, R.save i t

theorem all_le (i : Sensor) (t : Ω) : R.all t ≤ R.msg i t := iInf_le _ i

theorem all_eq {i j l : Sensor} (o : Order3 i j l) (t : Ω) :
    R.all t = R.msg i t ⊓ R.msg j t ⊓ R.msg l t := by
  refine le_antisymm (le_inf (le_inf (R.all_le _ _) (R.all_le _ _)) (R.all_le _ _)) (le_iInf ?_)
  intro a
  rcases o.cases a with rfl|rfl|rfl
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right

theorem joint_sub {i j l : Sensor} (o : Order3 i j l) (A : M.Family) (t : Ω) :
    R.joint A t ≤ R.single i A t + R.single j A t + R.single l A t := by
  unfold joint single Frame.info
  rw [R.all_eq o]
  exact (h_subadd _ _ _).trans (add_le_add_left (h_subadd _ _ _) _)

theorem joint_nonneg (A : M.Family) (t : Ω) : 0 ≤ R.joint A t := h_nonneg _ _
theorem single_nonneg (i : Sensor) (A : M.Family) (t : Ω) : 0 ≤ R.single i A t :=
  h_nonneg _ _
theorem single_pay (i : Sensor) (A : M.Family) (t : Ω) : R.single i A t ≤ R.rate i t :=
  (h_le_H _ _).trans (R.pay i t)
theorem single_joint (i : Sensor) (A : M.Family) (t : Ω) : R.single i A t ≤ R.joint A t :=
  h_anti _ (R.all_le i t)

theorem joint_mono {A B : M.Family} (h : A ≤ B) : Allow R.D.w (R.joint A) (R.joint B) :=
  R.D.mono_info _ (M.foot_sub h)

theorem inc {A B : M.Family} (h : A ≤ B) (i : Sensor) :
    Allow R.D.w (fun t => R.single i B t - R.single i A t)
      (fun t => R.joint B t - R.joint A t) := R.D.incr _ _ (R.all_le i) (M.foot_sub h)

theorem single_proj {A B : M.Family} (ha : A ≤ M.Y) (hb : B ≤ M.Y) {i : Sensor}
    (h : M.projS A i ≤ M.projS B i) : Allow R.D.w (R.single i A) (R.single i B) :=
  R.D.local_mono _ (R.fixed i) (M.foot_proj ha hb h)

theorem single_zero {A : M.Family} (ha : A ≤ M.Y) {i : Sensor} (h : A ≤ M.vanish i) :
    Allow R.D.w (R.single i A) 0 := by
  apply Allow.trans _ (R.fixed i)
  apply R.D.mono_info
  simpa only [inf_eq_left.mpr h] using M.foot_vanish (i:=i) ha

theorem loss_nonneg {A : M.Family} (ha : A ≤ M.Y) (i : Sensor) :
    Allow R.D.w 0 (R.loss i A) := by
  have hz := R.single_zero (show A ⊓ M.vanish i ≤ M.Y from inf_le_left.trans ha) inf_le_right
  refine ((R.inc (show A ⊓ M.vanish i ≤ A from inf_le_left) i).add hz).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold loss
  linarith

theorem psi_eq (i : Sensor) (A : M.Family) (t : Ω) :
    R.psi i A t = R.phi A t - R.phi (A ⊓ M.vanish i) t + R.loss i A t := by
  unfold psi phi loss
  linarith [congrArg (R.D.scale t * ·) (M.dim_projS A i)]

theorem super (A B : M.Family) :
    Allow R.D.w (fun t => R.phi A t + R.phi B t)
      (fun t => R.phi (A ⊔ B) t + R.phi (A ⊓ B) t) := by
  have h := R.D.submod R.all (M.foot A) (M.foot B)
  have hl : M.foot (A ⊓ B) ≤ M.foot A ⊓ M.foot B :=
    le_inf (M.foot_sub inf_le_left) (M.foot_sub inf_le_right)
  refine (h.add (R.D.mono_info R.all hl)).imp fun t => ?_
  unfold phi joint
  rw [show M.foot (A ⊔ B) = M.foot A ⊔ M.foot B from Submodule.map_sup _ _ _]
  linarith [congrArg (R.D.scale t * ·) (dimR_law A B)]

theorem phi_bot (t : Ω) : R.phi ⊥ t ≤ 0 := by
  rw [phi,dimR_bot,mul_zero,zero_sub]
  exact neg_nonpos.mpr (R.joint_nonneg _ t)

theorem recover_le {A : M.Family} (ha : A ≤ M.Y) :
    Allow R.D.w (R.phi A) (R.phi (A ⊓ M.N)) := by
  have hh := R.D.target R.all M.F R.recover (M.foot A)
  rw [M.foot_ker ha,M.dim_foot ha,M.dim_foot (inf_le_left.trans ha)] at hh
  refine hh.imp fun t => ?_
  unfold phi joint
  linarith

theorem incr_le {A B : M.Family} (h : A ≤ B) :
    Allow R.D.w (R.phi B) (fun t => R.phi A t + R.D.scale t * (dimR B - dimR A)) := by
  refine (R.joint_mono h).imp fun t => ?_
  unfold phi
  linarith

end ThreeSensors.Model.FiniteRun

end
