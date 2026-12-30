module

public import Rates.PencilRank

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

def n (i : Sensor) : ℝ := dimR (M.U i)
def v (i : Sensor) : ℝ := M.rd (M.U i)
def qij (i j : Sensor) : ℝ := M.rd (M.U i ⊓ M.U j)
def qi (i : Sensor) : ℝ := M.rd (M.Hi i)
def kap (i : Sensor) : ℝ := M.rd (M.Ni i)
def g (i : Sensor) : ℝ := M.rd (M.U i ⊔ M.H)
def w (i : Sensor) : ℝ := M.rd (M.U i ⊔ M.Nplus)
def d : ℝ := ∑ i, M.n i - M.Q - M.s

theorem b100_eq (i : Sensor) : M.b100 i = M.n i - M.v i := by
  change dimR (M.S {i}) = _
  rw [M.S_one,M.dimR_pull]
  rfl

theorem v_le_n (i : Sensor) : M.v i ≤ M.n i := by
  rw [← sub_nonneg,← M.b100_eq]
  exact Nat.cast_nonneg _

theorem C₀_le (i : Sensor) : M.C₀ ≤ M.U i := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  rw [M.C₀_eq o]
  exact inf_le_left.trans inf_le_left

theorem dimR_incident_H (i : Sensor) :
    dimR (M.U i ⊔ M.H) + dimR (M.Hi i) = M.n i + dimR M.H :=
  dimR_law _ _

theorem dimR_incident_N (i : Sensor) :
    dimR (M.U i ⊔ M.Nplus) + dimR (M.Ni i) = M.n i + dimR M.Nplus :=
  dimR_law _ _

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem pair_le_Hi : M.U i ⊓ M.U j ≤ M.Hi i := by rw [M.Hi_eq o];exact le_sup_left

theorem dimR_Hi : dimR (M.Hi i) =
    dimR (M.U i ⊓ M.U j) + dimR (M.U i ⊓ M.U l) - dimR M.C₀ := by
  have h := dimR_law (M.U i ⊓ M.U j) (M.U i ⊓ M.U l)
  rw [Dimension.inf01_02,← M.Hi_eq o] at h
  rw [M.C₀_eq o]
  exact eq_sub_of_add_eq h

theorem dimR_H : dimR M.H = dimR (M.U i ⊓ M.U j) + dimR (M.U i ⊓ M.U l) +
    dimR (M.U j ⊓ M.U l) - 2 * dimR M.C₀ := by
  have h := dimR_law (M.U i ⊓ M.U j ⊔ M.U i ⊓ M.U l) (M.U j ⊓ M.U l)
  rw [Dimension.inf01_02_12,← M.H_eq o,← M.Hi_eq o] at h
  have h₁ := M.dimR_Hi o
  rw [M.C₀_eq o] at h₁ ⊢
  unfold Dimension.triple at h
  linarith

variable (h : M.Valid)
include h

theorem dimR_Ni : dimR (M.Ni i) = M.d - dimR (M.U j ⊓ M.U l) := by
  have h₁ := dimR_law (M.U i) (M.U j ⊔ M.U l)
  rw [← sup_assoc,M.sumU_top h.2.2.2.2.2 o,M.dimR_top,← M.Ni_eq o] at h₁
  rw [d,o.sum]
  unfold n
  linarith [dimR_law (M.U j) (M.U l)]

theorem dimR_Nplus : dimR M.Nplus = 2 * M.d -
    (dimR (M.U i ⊓ M.U j) + dimR (M.U i ⊓ M.U l) + dimR (M.U j ⊓ M.U l)) := by
  have h₁ := dimR_law (M.Ni i) (M.Ni j)
  rw [M.sup_Ni o,M.inf_Ni o,M.dimR_Ni o h,M.dimR_Ni o.swap h] at h₁
  linarith

theorem b110_eq :
    M.b110 i j = M.n i + M.n j - M.Q - M.qij i j := by
  change dimR (M.S {i,j}) + dimR (M.S {i} ⊓ M.S {j}) = _
  rw [M.S_two,M.S_one,M.S_one,← M.pull_inf,M.dimR_pull,M.dimR_pull,M.rd_pair h o]
  unfold n qij
  linarith [dimR_law (M.U i) (M.U j)]

theorem b211_first :
    (M.s : ℝ) + M.τ + (dimR (M.S {i,j} ⊓ M.S {i,l}) + dimR (M.S {i} ⊓ M.J)) =
      (∑ t, M.n t) + M.n i - M.Q - M.rd M.C₀ - (M.w i + M.qi i) := by
  rw [M.S_two,M.S_two,M.S_one,M.J_pull, ← M.pull_inf,← M.pull_inf,
    ← M.sup_Nplus_eq o,← show M.Hi i = M.U i ⊓ M.H from rfl, M.dimR_pull,M.dimR_pull,M.tau_rank]
  have h₁ := M.dimR_incident_N i
  rw [M.dimR_Ni o h,M.dimR_Nplus o h] at h₁
  rw [M.dimR_Hi o]
  unfold w qi
  unfold d at h₁
  linarith

theorem b211_second :
    (M.s : ℝ) + M.τ + (dimR (M.coordZ i) + dimR (M.S {i} ⊓ M.C)) =
      (∑ t, M.n t) + M.n i - M.Q - M.rd M.C₀ - (M.g i + M.kap i) := by
  rw [M.coordZ_pull,M.S_one,M.C_pull,← M.pull_inf,← show M.Ni i = M.U i ⊓ M.Nplus from rfl,
    M.dimR_pull,M.dimR_pull,M.tau_rank]
  have h₁ := M.dimR_incident_H i
  rw [M.dimR_Hi o, M.dimR_H o] at h₁
  rw [M.dimR_Ni o h]
  unfold g kap d
  linarith

theorem b211_eq :
    M.b211 i j l = (∑ t, M.n t) + M.n i - M.Q - M.rd M.C₀ -
      min (M.w i + M.qi i) (M.g i + M.kap i) := by
  have hf := M.b211_first o h
  have hs := M.b211_second o h
  unfold dimR at hf hs
  rw [b211,add_max,hf,hs]
  rcases le_total (M.w i + M.qi i) (M.g i + M.kap i) with ha|ha
  · rw [min_eq_left ha,max_eq_left (by linarith)]
  · rw [min_eq_right ha,max_eq_right (by linarith)]

omit o in
theorem b111_eq (m : ℝ) : M.b111 m = (∑ t, M.n t) - M.Q - M.rd M.C₀ -
    M.rd M.H - M.tOf m := by
  rw [b111,tOf,ell,M.c_rank,M.f_rank,M.tau_rank,M.dimR_Nplus Order3.base h,M.dimR_H Order3.base,d]
  ring

end ThreeSensors.Model

end
