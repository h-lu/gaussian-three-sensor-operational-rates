module

public import Rates.Restriction

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun

open FD
variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)


variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem pair_zero (A : M.Space) : M.pairG i A ⊓ M.vanish j = ⊥ := by
  have h : M.pairG i A ≤ M.cancel (fun _ => A) := inf_le_left
  have hd := M.pairG_disj o A A
  unfold pairG at h hd ⊢
  rw [← inf_assoc,inf_eq_left.mpr h] at hd
  exact hd

theorem pair_charge {A : M.Space} (hj : A ≤ M.U j) (hl : A ≤ M.U l) :
    Allow R.D.w (R.phi (M.pairG i A)) (fun t => R.D.scale t * M.rd A) := by
  have hr := M.put_le o bot_le hj hl
  have he := (M.pairG_eq o A).symm
  have h := R.empty o hr he (by simp) (by rw [M.proj_pairG o]; simp)
    (by rw [M.proj_pairG o.flip]; simp)
  rw [inf_eq_left.mpr (M.pairG_vanish i A),pair_zero o,pair_zero o.flip] at h
  simp only [Order3.put₁,Order3.put₂,Order3.put₃,bot_sup_eq,sup_idem] at h
  refine h.imp fun t => ?_
  linarith [R.phi_bot t]

variable {L : Sensor → M.Space} (hL : L ≤ M.U)
include hL

theorem side_charge :
    Allow R.D.w (R.phi (M.side L i)) (fun t => R.D.scale t * M.rd (L j ⊓ L l)) := by
  rw [side,M.cancel_vanish o]
  exact R.pair_charge o (inf_le_left.trans (hL j)) (inf_le_right.trans (hL l))

theorem shared_charge :
    Allow R.D.w (R.phi (M.pairG i (M.shared L))) (fun t => R.D.scale t * M.rd (M.shared L)) := by
  rw [M.shared_eq L o]
  exact R.pair_charge o ((inf_le_left.trans inf_le_right).trans (hL j))
    (inf_le_right.trans (hL l))

omit hL in
theorem adjacent_lower (L : Sensor → M.Space) :
    Allow R.D.w (fun t => R.phi (M.side L j) t + R.phi (M.side L l) t)
      (R.phi (M.side L j ⊔ M.side L l)) := by
  have h := R.super (M.side L j) (M.side L l)
  rw [M.side_disj L o.rot] at h
  exact h.imp fun t => by linarith [R.phi_bot t]

omit o hL in
theorem adjacent_cut (L : Sensor → M.Space) :
    (M.side L j ⊔ M.side L l) ⊓ M.vanish j = M.side L j :=
  le_antisymm (le_inf (inf_le_left.trans (sup_le (M.side_le _ _) (M.side_le _ _))) inf_le_right)
    (le_inf le_sup_left inf_le_right)

theorem adjacent_upper :
    Allow R.D.w (fun t => 2 * R.phi (M.side L j ⊔ M.side L l) t)
      (fun t => R.D.scale t * M.rd (M.node L i) +
        R.phi (M.pairG i (M.shared L)) t + R.phi (M.side L j) t + R.phi (M.side L l) t) := by
  have hr := M.put_le o ((M.node_le L i).trans (hL i)) (inf_le_right.trans (hL j) :
    L i ⊓ L j ≤ M.U j) (inf_le_right.trans (hL l) : L i ⊓ L l ≤ M.U l)
  have he := (M.adjacent L o).symm
  have h := R.empty o hr he
    (by rw [← he,M.proj_cancel o];simp [M.node_eq L o])
    (by rw [← he,M.proj_cancel o.rot];simp;exact le_sup_of_le_right (by rw [M.node_eq L o];exact le_sup_left))
    (by rw [← he,M.proj_cancel o.rot'];simp;exact le_sup_of_le_left (by rw [M.node_eq L o];exact le_sup_right))
  rw [M.adjacent_inf L o,adjacent_cut L,sup_comm (M.side L j) (M.side L l),
    adjacent_cut L,sup_comm (M.side L l) (M.side L j)] at h
  have h₁ : L i ⊓ L j ≤ M.node L i := by rw [M.node_eq L o];exact le_sup_left
  have h₂ : L i ⊓ L l ≤ M.node L i := by rw [M.node_eq L o];exact le_sup_right
  simpa only [Order3.put₁,Order3.put₂,Order3.put₃,sup_eq_left.mpr h₁,sup_eq_left.mpr h₂] using h

theorem adjacent_charge :
    Allow R.D.w (fun t => R.phi (M.side L j) t + R.phi (M.side L l) t)
      (fun t => R.D.scale t * (M.rd (M.node L i) + M.rd (M.shared L))) := by
  refine (((R.adjacent_lower o L).mul 2).add ((R.adjacent_upper o hL).add
    (R.shared_charge o hL))).imp fun t => ?_
  linarith

theorem net_lower :
    Allow R.D.w (fun t => R.phi (M.side L i) t + R.phi (M.side L j) t + R.phi (M.side L l) t)
      (fun t => R.phi (M.net L) t + R.D.scale t * M.rd (M.shared L)) := by
  have h := R.super (M.side L j ⊔ M.side L l) (M.side L i)
  rw [M.net_eq L o,M.adjacent_side L o] at h
  exact (((R.adjacent_lower o L).add h).add (R.shared_charge o hL)).imp fun t => by linarith

theorem net_upper :
    Allow R.D.w (fun t => 2 * R.phi (M.net L) t)
      (fun t => R.D.scale t * M.rd (M.edgeSum L) +
        R.phi (M.side L i) t + R.phi (M.side L j) t + R.phi (M.side L l) t) := by
  have h := R.empty o ((M.node_le L).trans hL) (show M.cancel (M.node L) = M.net L from rfl)
    (M.proj_net L o).ge (M.proj_net L o.rot).ge (M.proj_net L o.rot').ge
  rw [M.net_inf L o,M.net_inf L o.rot,M.net_inf L o.rot',M.node_sup L o,
    sup_eq_left.mpr (show M.node L l ≤ M.edgeSum L from inf_le_right)] at h
  exact h

theorem net_bound :
    Allow R.D.w (R.phi (M.net L)) (fun t => R.D.scale t * (M.rd (M.edgeSum L) + M.rd (M.shared L))) :=
  ((R.net_lower o hL).add (R.net_upper o hL)).imp fun t => by linarith

theorem sides_bound :
    Allow R.D.w (fun t => R.phi (M.side L i) t + R.phi (M.side L j) t + R.phi (M.side L l) t)
      (fun t => R.D.scale t * (M.rd (M.edgeSum L) + 2 * M.rd (M.shared L))) :=
  ((R.net_lower o hL).add (R.net_bound o hL)).imp fun t => by linarith

end ThreeSensors.Model.FiniteRun

end
