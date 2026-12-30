module

public import Rates.Physical

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun


variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)

open FD
@[instance_reducible] def duo (i j : Sensor) : R.D.Label := fun t => R.msg i t ⊓ R.msg j t
def pairInfo (i j : Sensor) (A : M.Family) := R.D.info (R.duo i j) (M.foot A)
def potential (i j : Sensor) (A : M.Family) (t : Ω) :=
  R.D.scale t * dimR A - R.pairInfo i j A t

theorem fixed_sub (i : Sensor) {K : Submodule ℝ M.X} (hk : K ≤ (M.reading i).ker) :
    Allow R.D.w (R.D.info (R.msg i) K) 0 :=
  (R.D.mono_info _ hk).trans (R.fixed i)

theorem duo_fixed (i j : Sensor) :
    Allow R.D.w (R.D.info (R.duo i j) ((M.reading i).ker ⊓ (M.reading j).ker)) 0 := by
  refine ((R.fixed_sub i (inf_le_left (b:=(M.reading j).ker))).add
    (R.fixed_sub j (inf_le_right (a:=(M.reading i).ker)))).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold Frame.info duo
  linarith [h_subadd (R.msg i t) (R.msg j t)
    (R.D.view ((M.reading i).ker ⊓ (M.reading j).ker) t)]

theorem duo_bot (i j : Sensor) : Allow R.D.w (R.D.info (R.duo i j) ⊥) 0 :=
  (R.D.mono_info _ bot_le).trans (R.duo_fixed i j)

theorem potential_super (i j : Sensor) (A B : M.Family) :
    Allow R.D.w (fun t => R.potential i j A t + R.potential i j B t)
      (fun t => R.potential i j (A ⊔ B) t + R.potential i j (A ⊓ B) t) := by
  have h := R.D.submod (R.duo i j) (M.foot A) (M.foot B)
  have hl : M.foot (A ⊓ B) ≤ M.foot A ⊓ M.foot B :=
    le_inf (M.foot_sub inf_le_left) (M.foot_sub inf_le_right)
  refine (h.add (R.D.mono_info (R.duo i j) hl)).imp fun t => ?_
  unfold potential pairInfo
  rw [show M.foot (A ⊔ B) = M.foot A ⊔ M.foot B from Submodule.map_sup _ _ _]
  linarith [congrArg (R.D.scale t * ·) (dimR_law A B)]

theorem pair_proj {A B : M.Family} {i j : Sensor} (ha : A ≤ M.Y) (hb : B ≤ M.Y)
    (he : ∀ x ∈ A, ∃ y ∈ B, y i = x i ∧ y j = x j) :
    Allow R.D.w (R.pairInfo i j A) (R.pairInfo i j B) := by
  apply R.D.local_mono _ (R.duo_fixed i j)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hi,hj⟩ := he x hx
  refine Submodule.mem_sup.mpr ⟨M.rise y,⟨y,hy,rfl⟩,M.rise (x-y),?_,by
    rw [map_sub,add_sub_cancel]⟩
  have hz := M.Y.sub_mem (ha hx) (hb hy)
  exact ⟨M.rise_zero hz (by rw [Pi.sub_apply,hi,sub_self]),
    M.rise_zero hz (by rw [Pi.sub_apply,hj,sub_self])⟩

variable {q : ℚ} {i j l : Sensor} (o : Order3 i j l)
include o

theorem clip_alike (h : M.Exception q) {A : M.Family} (ha : A ≤ M.narrow q) :
    Alike R.D.w (R.potential i j (A.map (M.clipPair o))) (R.potential i j A) := by
  have hl := ha.trans (M.narrow_le q)
  have hu := hl.trans M.N_le
  have hh : A.map (M.clipPair o) ≤ M.Y := by
    rintro _ ⟨x,hx,rfl⟩
    exact M.panel_le o h (M.clip_mem o (ha hx))
  have hv : Alike R.D.w (R.pairInfo i j (A.map (M.clipPair o))) (R.pairInfo i j A) := by
    constructor
    · apply R.pair_proj hh hu
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,(M.clip_i o x).symm,(M.clip_j o x).symm⟩
    apply R.pair_proj hu hh
    exact fun x hx => ⟨_,⟨x,hx,rfl⟩,M.clip_i o x,M.clip_j o x⟩
  exact hv.symm.imp fun t => by rw [potential,potential,M.clip_inj o hl];ring

theorem close_step (h : M.Exception q) :
    Allow R.D.w (R.step q) (fun t =>
      R.potential i j (h.hide i j l 1 (-1)) t - R.potential i j (h.blank i j l) t) := by
  have h₁ := R.potential_super i j (h.blank i j l) ((M.narrow q).map (M.clipPair o))
  rw [h.equal_sup o,h.equal_inf o] at h₁
  have h₂ := R.D.incr R.all (R.duo i j) (fun t => le_inf (R.all_le i t) (R.all_le j t))
    (M.foot_sub (M.net_narrow q))
  have h₃ := (R.clip_alike o h le_rfl).ge
  have h₄ := (R.clip_alike o h (M.net_narrow q)).le
  refine (((h₁.add h₃).add h₄).add h₂).imp fun t => ?_
  unfold step phi potential joint pairInfo
  linarith

theorem far_pre (h : M.Exception q) :
    Allow R.D.w (R.potential i j (h.hide i j l (coeff q i) (coeff q j)))
      (fun t => R.D.scale t * M.qSmall + R.psi i (M.side M.small l) t) := by
  let A := h.hide i j l (coeff q i) (coeff q j)
  let B := h.jointKernel i j l
  have hu : B ≤ M.Y := inf_le_left.trans (inf_le_left.trans (M.panel_le o h))
  have hi := R.D.mono_info (R.duo i j) (M.foot_sub (show B ≤ A from inf_le_left))
  have hv := R.single_zero hu (h.joint_vanish _ _ _)
  have hr := R.recover_le hu
  rw [show B ⊓ M.N = _ from h.joint_N o] at hr
  have hd : dimR (M.side M.small l) = dimR (M.projS (M.side M.small l) i) := by
    rw [M.side_proj _ o.rot',side,M.cancel_vanish o.rot',M.dim_pairG]
  refine ((hi.add hv).add hr).imp fun t => ?_
  have hx : R.joint B t ≤ R.pairInfo i j B t + R.single l B t := by
    unfold joint pairInfo single Frame.info
    rw [R.all_eq o]
    exact h_subadd _ _ _
  rw [Pi.zero_apply]
  unfold potential psi phi
  rw [hd]
  change R.D.scale t * dimR A - R.pairInfo i j A t - _ ≤
    R.pairInfo i j B t + _ + _ - (R.pairInfo i j A t + _ + _)
  linarith [R.single_joint i (M.side M.small l) t,
    mul_le_mul_of_nonneg_left (show dimR A - dimR B ≤ _ from h.q_bound i j l) (R.D.scale_nonneg t)]

end ThreeSensors.Model.FiniteRun

end
