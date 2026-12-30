module

public import Rates.Order
public import Rates.Fibers

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

open Dimension

/-- Projected rank. -/
def rd (A : M.Space) : ℝ := dimR (A.map M.D)
def Q : ℝ := M.rd ⊤
def T : M.Space := M.B.range
def C₀ : M.Space := triple (M.U 0) (M.U 1) (M.U 2)
def H : M.Space := pairs (M.U 0) (M.U 1) (M.U 2)
def Nplus : M.Space := core (M.U 0) (M.U 1) (M.U 2)
def Hi (i : Sensor) := M.U i ⊓ M.H
def Ni (i : Sensor) := M.U i ⊓ M.Nplus

@[simp] theorem rd_bot : M.rd ⊥ = 0 := by rw [rd,Submodule.map_bot,dimR_bot]
theorem rd_nonneg (A : M.Space) : 0 ≤ M.rd A := dimR_nonneg _
theorem rd_mono {A B : M.Space} (h : A ≤ B) : M.rd A ≤ M.rd B :=
  dimR_mono (Submodule.map_mono h)

theorem rd_submod (A B : M.Space) :
    M.rd (A ⊔ B) + M.rd (A ⊓ B) ≤ M.rd A + M.rd B := by
  unfold rd
  rw [Submodule.map_sup,← dimR_law (A.map M.D) (B.map M.D)]
  exact add_le_add le_rfl (dimR_mono (le_inf (Submodule.map_mono inf_le_left)
    (Submodule.map_mono inf_le_right)))

theorem rd_diminish {A B : M.Space} (h : A ≤ B) (Z : M.Space) :
    M.rd (B ⊔ Z) - M.rd B ≤ M.rd (A ⊔ Z) - M.rd A := by
  have h₁ := M.rd_submod B (A ⊔ Z)
  rw [← sup_assoc,sup_eq_left.mpr h] at h₁
  linarith [M.rd_mono (le_inf h (show A ≤ A ⊔ Z from le_sup_left))]

theorem rd_eq (A : M.Space) : M.rd A = dimR A - dimR (M.T ⊓ A) := by
  have h := dimR_map M.D A
  rw [M.ker_D,inf_comm] at h
  exact eq_sub_of_add_eq h

theorem rd_sup (A : M.Space) : M.rd A + dimR M.T = dimR (M.T ⊔ A) := by
  rw [M.rd_eq]
  linarith [dimR_law M.T A]

@[simp] theorem dimR_T : dimR M.T = M.s := by
  rw [T,dimR,LinearMap.finrank_range_of_inj M.injective_B,finrank_vec]

theorem dimR_top : dimR (⊤ : M.Space) = M.Q + M.s := by
  have h := M.rd_sup ⊤
  rw [sup_top_eq,M.dimR_T] at h
  exact h.symm

theorem H_le_Nplus : M.H ≤ M.Nplus := pairs_le_core _ _ _
theorem Hi_le_Ni (i : Sensor) : M.Hi i ≤ M.Ni i := inf_le_inf_left _ M.H_le_Nplus

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem C₀_eq : M.C₀ = M.U i ⊓ M.U j ⊓ M.U l := by
  unfold C₀ triple
  rcases o.enum with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ac_rfl

theorem H_eq : M.H = M.U i ⊓ M.U j ⊔ M.U i ⊓ M.U l ⊔ M.U j ⊓ M.U l := by
  unfold H pairs
  rcases o.enum with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ac_rfl

theorem Nplus_eq : M.Nplus =
    (M.U i ⊔ M.U j) ⊓ (M.U i ⊔ M.U l) ⊓ (M.U j ⊔ M.U l) := by
  unfold Nplus core
  rcases o.enum with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ac_rfl

theorem Hi_eq : M.Hi i = M.U i ⊓ M.U j ⊔ M.U i ⊓ M.U l := by
  rw [Hi,M.H_eq o,inf_comm]
  have h : M.U i ⊓ M.U j ⊔ M.U i ⊓ M.U l ≤ M.U i := sup_le inf_le_left inf_le_left
  rw [sup_inf_assoc_of_le _ h]
  exact sup_eq_left.mpr (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_left)))

theorem Ni_eq : M.Ni i = M.U i ⊓ (M.U j ⊔ M.U l) := by
  rw [Ni,M.Nplus_eq o,← inf_assoc]
  have hl : M.U i ≤ (M.U i ⊔ M.U j) ⊓ (M.U i ⊔ M.U l) := le_inf le_sup_left le_sup_left
  rw [inf_eq_left.mpr hl]

theorem sup_H_eq : M.U i ⊔ M.H = M.U i ⊔ M.U j ⊓ M.U l := by
  rw [M.H_eq o,← sup_assoc,sup_eq_left.mpr (sup_le inf_le_left inf_le_left)]

theorem sup_Nplus_eq : M.U i ⊔ M.Nplus = (M.U i ⊔ M.U j) ⊓ (M.U i ⊔ M.U l) := by
  rw [M.Nplus_eq o]
  refine le_antisymm (sup_le (le_inf le_sup_left le_sup_left) inf_le_left) ?_
  have he := sup_inf_assoc_of_le (M.U j) (show M.U i ≤ M.U i ⊔ M.U l from le_sup_left)
  refine (le_of_eq he).trans (sup_le_sup_left ?_ _)
  exact le_inf (le_inf (inf_le_left.trans le_sup_right) inf_le_right) (inf_le_left.trans le_sup_left)

theorem inf_sup_H : (M.U i ⊔ M.H) ⊓ (M.U j ⊔ M.H) = M.H := by
  rw [M.sup_H_eq o,M.sup_H_eq o.swap]
  refine le_antisymm ?_ ?_
  · rintro x ⟨ha,hb⟩
    obtain ⟨a,ha₁,c,⟨hc,hc'⟩,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b,hb₁,d,⟨hd,hd'⟩,he⟩ := Submodule.mem_sup.mp hb
    have h : a - d ∈ M.U i ⊓ M.U j := by
      refine ⟨(M.U i).sub_mem ha₁ hd,?_⟩
      have e : a-d=b-c := by rw [sub_eq_sub_iff_add_eq_add]; exact he.symm
      rw [e]
      exact (M.U j).sub_mem hb₁ hc
    rw [M.H_eq o]
    exact Submodule.mem_sup.mpr ⟨a,Submodule.mem_sup.mpr
      ⟨a-d,h,d,⟨hd,hd'⟩,sub_add_cancel _ _⟩,c,⟨hc,hc'⟩,rfl⟩
  · rw [← M.sup_H_eq o,← M.sup_H_eq o.swap]
    exact le_inf le_sup_right le_sup_right

theorem sup_Ni : M.Ni i ⊔ M.Ni j = M.Nplus := by
  refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
  rw [M.Ni_eq o,M.Ni_eq o.swap,M.Nplus_eq o]
  rintro x ⟨⟨h,h'⟩,h''⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨a,⟨ha,?_⟩,b,⟨hb,?_⟩,rfl⟩
  · simpa using (M.U j ⊔ M.U l).sub_mem h'' (Submodule.mem_sup_left hb)
  · simpa using (M.U i ⊔ M.U l).sub_mem h' (Submodule.mem_sup_left ha)

theorem inf_Ni : M.Ni i ⊓ M.Ni j = M.U i ⊓ M.U j := by
  rw [M.Ni_eq o,M.Ni_eq o.swap]
  exact le_antisymm (inf_le_inf inf_le_left inf_le_left)
    (le_inf (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf inf_le_right (inf_le_left.trans le_sup_left)))

end ThreeSensors.Model

end
