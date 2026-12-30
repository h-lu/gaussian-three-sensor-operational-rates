module

public import Rates.Prefixes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

open Prefix

theorem group_insert (b : Block) (J : Finset Block) :
    M.group (insert b J) = M.common b ⊔ M.group J := Finset.iSup_insert _ _ _

theorem group_first : M.group first = M.C₀ := by
  rw [group,first,Finset.iSup_singleton,M.common_all]
  rfl

theorem group_second (i j : Sensor) : M.group (second i j) = M.U i ⊓ M.U j := by
  rw [second,M.group_insert,M.group_first,M.common_pair]
  exact sup_eq_left.mpr (le_inf (M.C₀_le i) (M.C₀_le j))

theorem br_full {A : M.Space} (ha : M.rd A = M.Q) (L : Set Dir)
    {u : ℝ} (hu : 0 ≤ u) : M.br L u A = M.Q - 2*u := by
  have htop (Z : M.Space) : M.rd (A ⊔ Z) = M.Q :=
    le_antisymm (M.rd_mono le_top) (ha.ge.trans (M.rd_mono le_sup_left))
  refine le_antisymm ?_ (le_br_iff.mpr ?_)
  · have := M.br_plane L u A
    rw [htop] at this
    linarith
  · exact ⟨by linarith,fun ξ _ => by rw [htop]; linarith,by rw [htop];linarith⟩

theorem sup_E_axis (i : Sensor) (ξ : Dir) (h : ξ ≠ Dir.axis i) :
    M.U i ⊔ M.E ξ = M.U i ⊔ M.Nplus := by
  have hle : M.E (.axis i) ≤ M.U i := by rw [M.E_axis]; exact inf_le_left
  rw [← M.E_sup h.symm, ← sup_assoc, sup_eq_left.mpr hle]

theorem br_axis {A : M.Space} (i : Sensor) (h : M.U i ≤ A) {L : Set Dir}
    (hi : Dir.axis i ∈ L) {u : ℝ} (hu : 0 ≤ u) :
    M.br L u A = min (M.rd A - u) (M.rd (A ⊔ M.Nplus) - 2*u) := by
  have hle : M.E (.axis i) ≤ A := by rw [M.E_axis];exact inf_le_left.trans h
  have h₁ := M.br_line u A _ hi
  rw [sup_eq_left.mpr hle] at h₁
  refine le_antisymm (le_min (le_sub_iff_add_le.mpr h₁)
    (le_sub_iff_add_le.mpr (M.br_plane L u A))) (le_br_iff.mpr ?_)
  refine ⟨(min_le_left _ _).trans (by linarith),?_,le_sub_iff_add_le.mp (min_le_right _ _)⟩
  intro ξ _
  by_cases he : ξ = Dir.axis i
  · subst ξ
    rw [sup_eq_left.mpr hle]
    exact le_sub_iff_add_le.mp (min_le_left _ _)
  · have ha : A ⊔ M.E ξ = A ⊔ M.Nplus := by
      rw [← M.E_sup (Ne.symm he), ← sup_assoc,sup_eq_left.mpr hle]
    rw [ha]
    exact le_sub_iff_add_le.mp ((min_le_right _ _).trans (by linarith))

theorem br_U (i : Sensor) {L : Set Dir} (hi : Dir.axis i ∈ L) {u : ℝ} (hu : 0 ≤ u) :
    M.br L u (M.U i) = min (M.v i - u) (M.w i - 2*u) :=
  M.br_axis i le_rfl hi hu

theorem br_G (i : Sensor) {L : Set Dir} (hi : Dir.axis i ∈ L) {u : ℝ} (hu : 0 ≤ u) :
    M.br L u (M.U i ⊔ M.H) = min (M.g i - u) (M.w i - 2*u) := by
  rw [M.br_axis i le_sup_left hi hu,sup_assoc,sup_eq_right.mpr M.H_le_Nplus]
  rfl

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem group_third : M.group (third i j l) = M.Hi i := by
  rw [third,M.group_insert,M.group_second,M.common_pair,sup_comm,M.Hi_eq o]

theorem group_heavy : M.group (fourth i j l true) = M.U i := by
  change M.group (insert (Block.single i) (third i j l)) = _
  rw [M.group_insert,M.group_third o,M.common_single]
  exact sup_eq_left.mpr inf_le_left

theorem group_balanced : M.group (fourth i j l false) = M.H := by
  change M.group (insert (Block.pair j l) (third i j l)) = _
  rw [M.group_insert,M.group_third o,M.common_pair,M.Hi_eq o,M.H_eq o,sup_comm]

theorem group_fifth : M.group (fifth i j l) = M.U i ⊔ M.H := by
  rw [fifth,M.group_insert,M.common_single,M.group_balanced o]

theorem rd_sixth (hm : M.Valid) : M.rd (M.group (sixth i j l)) = M.Q := by
  rw [sixth,M.group_insert,M.common_single,M.group_fifth o,← sup_assoc, sup_comm (M.U j)]
  exact le_antisymm (M.rd_mono le_top) ((M.rd_pair hm o).ge.trans (M.rd_mono le_sup_left))

omit o in
theorem rd_all (hm : M.Valid) : M.rd (M.group Finset.univ) = M.Q :=
  le_antisymm (M.rd_mono le_top) ((M.rd_sixth Order3.base hm).ge.trans
    (M.rd_mono (M.group_mono (Finset.subset_univ _))))

end ThreeSensors.Model

end
