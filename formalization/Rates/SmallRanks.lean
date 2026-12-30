module

public import Rates.CommonImage

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


open Dimension

def drop (i : Sensor) := dimR (M.Ki i) - dimR (M.side M.small i)
def qSmall := M.rd (M.edgeSum M.small)

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem drop_eq : M.drop i =
    dimR (M.U j ⊓ M.U l) - dimR (M.small j ⊓ M.small l) := by
  rw [drop,M.Ki_eq o,side,M.cancel_vanish o,M.dim_pairG,M.dim_pairG]

theorem rd_pair_small : M.rd (M.small j ⊓ M.small l) = M.qij j l - M.drop i := by
  rw [M.drop_eq o,M.small_rank]

theorem dim_node (L : Sensor → M.Space) : dimR (M.node L i) =
    dimR (L i ⊓ L j) + dimR (L i ⊓ L l) - dimR (M.shared L) := by
  have h := dimR_law (L i ⊓ L j) (L i ⊓ L l)
  rw [inf01_02,← M.node_eq L o] at h
  rw [M.shared_eq L o]
  exact eq_sub_of_add_eq h

theorem dim_edges (L : Sensor → M.Space) :
    dimR (M.edgeSum L) = dimR (L i ⊓ L j) + dimR (L i ⊓ L l) +
    dimR (L j ⊓ L l) - 2 * dimR (M.shared L) := by
  have h := dimR_law (L i ⊓ L j ⊔ L i ⊓ L l) (L j ⊓ L l)
  rw [inf01_02_12,← M.edgeSum_eq L o,← M.node_eq L o] at h
  rw [M.dim_node o, M.shared_eq L o] at h
  rw [M.shared_eq L o]
  unfold triple at h
  linarith

theorem rd_node_small : M.rd (M.node M.small i) = M.qi i - M.drop j - M.drop l := by
  have hd := M.dim_node o M.small
  rw [M.small_shared,M.small_node] at hd
  rw [M.drop_eq o.swap,M.drop_eq o.rot',M.small_node,M.rd_small,qi,M.dimR_Hi o]
  linarith

theorem rd_edges_small : M.qSmall = M.rd M.H - M.drop i - M.drop j - M.drop l := by
  have hd := M.dim_edges o M.small
  rw [M.small_shared,M.small_edges] at hd
  rw [M.drop_eq o,M.drop_eq o.swap,M.drop_eq o.rot',qSmall,M.small_edges,M.rd_small,M.dimR_H o]
  linarith

omit o in
theorem small_net_le : M.net M.small ≤ M.N :=
  M.cancel_mono ((M.node_le M.small).trans M.small_le)

end ThreeSensors.Model

end
