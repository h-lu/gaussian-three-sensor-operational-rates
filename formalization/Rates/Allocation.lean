module

public import Rates.PairCharges

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


section
variable (M : Model)

theorem shrink_N {L : Sensor → M.Space} (hl : L ≤ M.U) (hh : M.Ni ≤ L) :
    M.cancel L = M.N := by
  refine le_antisymm (M.cancel_mono hl) (le_inf ?_ inf_le_right)
  intro x hx
  refine (M.mem_rect _ _).mpr fun i => hh i ?_
  obtain ⟨j,l,o⟩ := Order3.with_first i
  rw [← M.proj_N o]
  exact ⟨x,hx,rfl⟩

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem cancel_one (A : M.Space) : M.cancel (o.put A ⊥ ⊥) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨_,hj,hl,he⟩ := (M.mem_cancel_put o _ _ _ x).mp hx
  rw [Submodule.mem_bot] at hj hl
  simp only [hj,hl,add_zero] at he
  change x = 0
  funext t
  rcases o.cases t with rfl|rfl|rfl <;> assumption

theorem cancel_H : M.cancel (o.put (M.U i) (M.Hi j) (M.Hi l)) = M.KH := by
  rw [KH,← o.put_eq M.Hi]
  ext x
  rw [M.mem_cancel_put o,M.mem_cancel_put o,Order3.put₂,Order3.put₃]
  constructor
  · rintro ⟨hi,hj,hl,he⟩
    rw [add_assoc] at he
    refine ⟨⟨hi,?_⟩,hj,hl,by rwa [add_assoc]⟩
    rw [eq_neg_of_add_eq_zero_left he]
    exact M.H.neg_mem (M.H.add_mem hj.2 hl.2)
  · exact fun h => ⟨h.1.1,h.2⟩

theorem proj_KH : M.projS M.KH i = M.Hi i := M.proj_net _ o
theorem KH_inf : M.KH ⊓ M.vanish i = M.Ki i := M.net_inf _ o
theorem sup_Hi : M.Hi i ⊔ M.Hi j = M.H := M.node_sup _ o
end

namespace FiniteRun
open FD
variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)


variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem single_only {A : M.Space} (ha : A ≤ M.U i) :
    Allow R.D.w (fun t => R.D.scale t * (dimR A - M.rd A))
      (R.single i (M.possible (o.put A ⊥ ⊥))) := by
  have hr := M.put_le o ha bot_le bot_le
  have he := M.cancel_one o A
  let L := o.put A ⊥ ⊥
  have hp : R.Quota L i (fun t => R.D.scale t * dimR A - R.single i (M.possible L) t) := by
    refine Allow.exact fun t => ?_
    rw [show L i = A from o.put₁ _ _ _,sub_sub_cancel]
  have h := R.restrict o hr he hp (R.none _ hr (by simp)) (R.none _ hr (by simp))
  simp only [L,Order3.put₁,Order3.put₂,Order3.put₃,sup_bot_eq,Pi.zero_apply] at h
  exact h.imp fun t => by linarith [R.phi_bot t]

theorem alone :
    Allow R.D.w (R.save i) (fun t => R.D.scale t * M.v i) := by
  refine (R.single_only o (le_refl (M.U i))).imp fun t => ?_
  unfold save n v
  linarith [R.single_pay i (M.possible (o.put (M.U i) ⊥ ⊥)) t]

theorem pair (hm : M.Valid) :
    Allow R.D.w (fun t => R.save i t + R.save j t + R.loss l M.N t)
      (fun t => R.D.scale t * M.Q + R.phi (M.Ki l) t) := by
  let L := o.put (M.U i) (M.U j) (M.Ni l)
  have hr : L ≤ M.U := M.put_le o le_rfl le_rfl inf_le_left
  have he : M.cancel L = M.N := by
    apply M.shrink_N hr
    intro t
    rcases o.cases t with rfl|rfl|rfl <;> simp [L,Ni]
  have h := R.restrict o hr he (R.paid _ (by simp [L])) (R.paid _ (by simp [L]))
    (R.free hr he (by rw [M.proj_N o.rot'];simp [L]))
  have hl : M.Ni l ≤ M.U i ⊔ M.U j := by rw [M.Ni_eq o.rot'];exact inf_le_right
  simp only [L,Order3.put₁,Order3.put₂,Order3.put₃,sup_eq_left.mpr hl,M.rd_pair hm o] at h
  refine h.imp fun t => ?_
  rw [R.psi_eq,Ki]
  linarith

theorem with_H :
    Allow R.D.w (fun t => R.save i t + R.phi M.KH t)
      (fun t => R.D.scale t * M.g i + R.phi (M.Ki j) t + R.phi (M.Ki l) t) := by
  let L := o.put (M.U i) (M.Hi j) (M.Hi l)
  have hr : L ≤ M.U := M.put_le o le_rfl inf_le_left inf_le_left
  have he := M.cancel_H o
  have h := R.restrict o hr he (R.paid _ (by simp [L]))
    (R.free hr he (by rw [M.proj_KH o.rot];simp [L]))
    (R.free hr he (by rw [M.proj_KH o.rot'];simp [L]))
  simp only [L,Order3.put₁,Order3.put₂,Order3.put₃,sup_assoc,M.sup_Hi o.rot] at h
  have hu := M.KH_le.trans M.N_le
  refine ((h.add (R.loss_nonneg hu j)).add (R.loss_nonneg hu l)).imp fun t => ?_
  rw [R.psi_eq,R.psi_eq,M.KH_inf o.rot,M.KH_inf o.rot',Pi.zero_apply,g]
  linarith

theorem with_N :
    Allow R.D.w (fun t => R.save i t + R.phi M.N t + R.loss j M.N t + R.loss l M.N t)
      (fun t => R.D.scale t * M.w i + R.phi (M.Ki j) t + R.phi (M.Ki l) t) := by
  let L := o.put (M.U i) (M.Ni j) (M.Ni l)
  have hr : L ≤ M.U := M.put_le o le_rfl inf_le_left inf_le_left
  have he : M.cancel L = M.N := by
    apply M.shrink_N hr
    intro t
    rcases o.cases t with rfl|rfl|rfl <;> simp [L,Ni]
  have h := R.restrict o hr he (R.paid _ (by simp [L]))
    (R.free hr he (by rw [M.proj_N o.rot];simp [L]))
    (R.free hr he (by rw [M.proj_N o.rot'];simp [L]))
  simp only [L,Order3.put₁,Order3.put₂,Order3.put₃,sup_assoc,M.sup_Ni o.rot] at h
  refine h.imp fun t => ?_
  rw [R.psi_eq,R.psi_eq,Ki,Ki,w]
  linarith

theorem N_upper :
    Allow R.D.w (fun t => 2 * R.phi M.N t +
      R.loss i M.N t + R.loss j M.N t + R.loss l M.N t)
      (fun t => R.D.scale t * M.rd M.Nplus +
        R.phi (M.Ki i) t + R.phi (M.Ki j) t + R.phi (M.Ki l) t) := by
  have hr : M.Ni ≤ M.U := fun _ => inf_le_left
  have h := R.empty_strong o hr (M.shrink_N hr le_rfl)
    (M.proj_N o).ge (M.proj_N o.rot).ge (M.proj_N o.rot').ge
  rw [M.sup_Ni o,sup_eq_left.mpr (show M.Ni l ≤ M.Nplus from inf_le_right)] at h
  exact h

end ThreeSensors.Model.FiniteRun

end
