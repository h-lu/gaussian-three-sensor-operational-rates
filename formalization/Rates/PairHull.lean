module

public import Rates.Cancellation

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


open Dimension
variable (L : Sensor → M.Space)

def edgeSum := pairs (L 0) (L 1) (L 2)
def shared := triple (L 0) (L 1) (L 2)
def node (i : Sensor) := L i ⊓ M.edgeSum L
def net := M.cancel (M.node L)
def side (i : Sensor) := M.cancel L ⊓ M.vanish i

theorem node_le : M.node L ≤ L := fun _ => inf_le_left
theorem side_le (i : Sensor) : M.side L i ≤ M.cancel L := inf_le_left

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem shared_eq : M.shared L = L i ⊓ L j ⊓ L l := by
  unfold shared triple
  rcases o.enum with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ac_rfl

theorem edgeSum_eq : M.edgeSum L = L i ⊓ L j ⊔ L i ⊓ L l ⊔ L j ⊓ L l := by
  unfold edgeSum pairs
  rcases o.enum with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ac_rfl

theorem node_eq : M.node L i = L i ⊓ L j ⊔ L i ⊓ L l := by
  rw [node,M.edgeSum_eq L o,inf_comm]
  have h : L i ⊓ L j ⊔ L i ⊓ L l ≤ L i := sup_le inf_le_left inf_le_left
  rw [sup_inf_assoc_of_le _ h]
  exact sup_eq_left.mpr (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_left)))

theorem node_inf : M.node L i ⊓ M.node L j = L i ⊓ L j := by
  refine le_antisymm (inf_le_inf inf_le_left inf_le_left) ?_
  rw [M.node_eq L o,M.node_eq L o.swap,inf_comm (L j) (L i)]
  exact le_inf le_sup_left le_sup_left

theorem node_sup : M.node L i ⊔ M.node L j = M.edgeSum L := by
  rw [M.node_eq L o,M.node_eq L o.swap,M.edgeSum_eq L o,inf_comm (L j) (L i),
    ← sup_assoc]
  have h : L i ⊓ L j ≤ L i ⊓ L j ⊔ L i ⊓ L l := le_sup_left
  rw [sup_eq_left.mpr h]

theorem proj_net : M.projS (M.net L) i = M.node L i := by
  rw [net,M.proj_cancel o,M.node_sup L o.rot,inf_eq_left.mpr (show M.node L i ≤ M.edgeSum L
    from inf_le_right)]

theorem net_inf : M.net L ⊓ M.vanish i = M.side L i := by
  rw [net,M.cancel_vanish o,M.node_inf L o.rot,side,M.cancel_vanish o]

theorem side_disj : M.side L i ⊓ M.side L j = ⊥ := by
  rw [side,side,M.cancel_vanish o,M.cancel_vanish o.rot,M.pairG_disj o]

theorem side_in_net : M.side L i ≤ M.net L := by rw [← M.net_inf L o];exact inf_le_left

theorem side_proj : M.projS (M.side L i) j = L j ⊓ L l := by
  rw [side,M.cancel_vanish o,M.proj_pairG o]

theorem adjacent :
    M.side L j ⊔ M.side L l = M.cancel (o.put (M.node L i) (L i ⊓ L j) (L i ⊓ L l)) := by
  let R := o.put (M.node L i) (L i ⊓ L j) (L i ⊓ L l)
  apply M.eq_of_proj j
  · rw [side,side,M.cancel_vanish o.swap,M.cancel_vanish o.rot']
    refine sup_le (M.pairG_sub o.swap R _ ?_ ?_) (M.pairG_sub o.rot' R _ ?_ ?_)
    · simp [R,M.node_eq L o]
    · simp [R]
    · simp [R,M.node_eq L o]
    · simp [R]
  · refine (M.projS_mono (M.cancel_le R) j).trans ((M.projS_le R j).trans ?_)
    apply le_trans _ (M.projS_mono (show M.side L l ≤ M.side L j ⊔ M.side L l from le_sup_right) j)
    rw [M.side_proj L o.flip.rot]
    simp [R,inf_comm]
  · rw [M.cancel_vanish o.swap,Order3.put₁,Order3.put₃]
    apply le_sup_of_le_left
    rw [side,M.cancel_vanish o.swap]
    exact M.pairG_mono _ inf_le_right

theorem adjacent_inf :
    (M.side L j ⊔ M.side L l) ⊓ M.vanish i = M.pairG i (M.shared L) := by
  rw [M.adjacent L o,M.cancel_vanish o,Order3.put₂,Order3.put₃,inf01_02,
    M.shared_eq L o,triple]

theorem adjacent_side :
    (M.side L j ⊔ M.side L l) ⊓ M.side L i = M.pairG i (M.shared L) := by
  have h : M.side L j ⊔ M.side L l ≤ M.cancel L := sup_le (M.side_le L _) (M.side_le L _)
  change _ ⊓ (M.cancel L ⊓ M.vanish i) = _
  rw [← inf_assoc,inf_eq_left.mpr h,M.adjacent_inf L o]

theorem net_eq : (M.side L j ⊔ M.side L l) ⊔ M.side L i = M.net L := by
  apply M.eq_of_proj i
  · exact sup_le (sup_le (M.side_in_net L o.rot) (M.side_in_net L o.rot')) (M.side_in_net L o)
  · apply le_trans _ (M.projS_mono (show M.side L j ⊔ M.side L l ≤
      M.side L j ⊔ M.side L l ⊔ M.side L i from le_sup_left) i)
    rw [M.proj_net L o,M.adjacent L o,M.proj_cancel o]
    simp [M.node_eq L o]
  · rw [M.net_inf L o]; exact le_sup_right

end ThreeSensors.Model

end
