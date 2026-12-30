module

public import Rates.Run

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun

open FD
variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)


def Quota (L : Sensor → M.Space) (i : Sensor) (z : Ω → ℝ) :=
  Allow R.D.w (R.single i (M.possible L)) (fun t => R.D.scale t * dimR (L i) - z t)

theorem paid (L : Sensor → M.Space) {i : Sensor} (hi : L i = M.U i) :
    R.Quota L i (R.save i) := by
  refine Allow.exact fun t => ?_
  rw [hi,save,n,sub_sub_cancel]
  exact R.single_pay _ _ _

theorem none (L : Sensor → M.Space) (hl : L ≤ M.U) {i : Sensor} (hi : L i = ⊥) :
    R.Quota L i 0 := by
  have hh : M.possible L ≤ M.vanish i := by
    intro x hx
    have he := ((M.mem_possible L x).mp hx).1 i
    rw [hi] at he
    exact he
  refine (R.single_zero (M.possible_mono hl) hh).imp fun t => ?_
  rw [hi,dimR_bot,mul_zero,Pi.zero_apply,sub_zero]

theorem free {L : Sensor → M.Space} (hl : L ≤ M.U) {G : M.Family}
    (hg : M.cancel L = G) {i : Sensor} (hi : L i ≤ M.projS G i) :
    R.Quota L i (R.psi i G) := by
  subst G
  have hp := (M.projS_le L i).trans hi
  have he := le_antisymm hi ((M.projS_mono (M.cancel_le L) i).trans (M.projS_le L i))
  refine (R.single_proj (M.possible_mono hl) ((M.cancel_le L).trans (M.possible_mono hl))
    hp).imp fun t => ?_
  rw [psi,← he,sub_sub_cancel]

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem restrict {L : Sensor → M.Space} (hl : L ≤ M.U)
    {G : M.Family} (hg : M.cancel L = G) {x y z : Ω → ℝ}
    (hi : R.Quota L i x) (hj : R.Quota L j y) (hk : R.Quota L l z) :
    Allow R.D.w (fun t => x t + y t + z t)
      (fun t => R.D.scale t * M.rd (L i ⊔ L j ⊔ L l) + R.phi G t) := by
  have hs := R.recover_le (M.possible_mono hl)
  rw [M.possible_inf_N hl,hg] at hs
  unfold Quota at hi hj hk
  refine (((hi.add hj).add hk).add hs).imp fun t => ?_
  simp only [phi,M.dim_possible o]
  linarith [R.joint_sub o (M.possible L) t]

theorem empty_strong {L : Sensor → M.Space} (hl : L ≤ M.U) {G : M.Family}
    (hg : M.cancel L = G) (hpi : L i ≤ M.projS G i) (hpj : L j ≤ M.projS G j)
    (hpl : L l ≤ M.projS G l) :
    Allow R.D.w (fun t => 2 * R.phi G t + R.loss i G t + R.loss j G t + R.loss l G t)
      (fun t => R.D.scale t * M.rd (L i ⊔ L j ⊔ L l) +
        R.phi (G ⊓ M.vanish i) t + R.phi (G ⊓ M.vanish j) t + R.phi (G ⊓ M.vanish l) t) := by
  have h := R.restrict o hl hg (R.free hl hg hpi) (R.free hl hg hpj) (R.free hl hg hpl)
  refine h.imp fun t => ?_
  rw [R.psi_eq,R.psi_eq,R.psi_eq]
  linarith

theorem empty {L : Sensor → M.Space} (hl : L ≤ M.U) {G : M.Family}
    (hg : M.cancel L = G) (hpi : L i ≤ M.projS G i) (hpj : L j ≤ M.projS G j)
    (hpl : L l ≤ M.projS G l) :
    Allow R.D.w (fun t => 2 * R.phi G t)
      (fun t => R.D.scale t * M.rd (L i ⊔ L j ⊔ L l) +
        R.phi (G ⊓ M.vanish i) t + R.phi (G ⊓ M.vanish j) t + R.phi (G ⊓ M.vanish l) t) := by
  have h := R.empty_strong o hl hg hpi hpj hpl
  have ha : G ≤ M.Y := hg.ge.trans ((M.cancel_le L).trans (M.possible_mono hl))
  refine (((h.add (R.loss_nonneg ha i)).add
    (R.loss_nonneg ha j)).add (R.loss_nonneg ha l)).imp fun t => ?_
  rw [Pi.zero_apply]
  linarith

theorem budget (hm : M.Valid) :
    Allow R.D.w R.totalSave (fun t => R.D.scale t * M.Q + R.phi M.N t) := by
  have hh := R.restrict o (le_refl M.U) (show M.cancel M.U = M.N from rfl)
    (R.paid _ rfl) (R.paid _ rfl) (R.paid _ rfl)
  rw [M.sumU_top hm.2.2.2.2.2 o] at hh
  unfold totalSave
  simpa only [o.sum,Q] using hh

end ThreeSensors.Model.FiniteRun

end
