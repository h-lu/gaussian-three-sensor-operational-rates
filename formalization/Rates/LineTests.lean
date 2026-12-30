module

public import Rates.RowRank
public import Rates.Majority

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

/-- Characterization of the minimum parameter for a chosen collection of lines. -/
structure LineTests (L : Set Dir) (t : ℝ) : Prop where
  coord : ∀ i, Dir.axis i ∈ L
  half : t ≤ M.ell / 2
  line : ∀ ξ ∈ L, t ≤ M.eDir ξ
  tight : t = M.ell / 2 ∨ ∃ ξ ∈ L, t = M.eDir ξ

theorem tOf_max (a b : ℝ) : M.tOf (max a b) = min (M.tOf a) (M.tOf b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_right (by unfold tOf;linarith)]
  · rw [max_eq_left h,min_eq_left (by unfold tOf;linarith)]

theorem t_outer : M.tOf M.mOut = min (M.ell/2)
    (min (M.eDir (Dir.axis 0)) (min (M.eDir (Dir.axis 1)) (M.eDir (Dir.axis 2)))) := by
  rw [mOut,tOf_max,tOf_half,tOf_max,tOf_max,← M.tOf_mu,← M.tOf_mu (Dir.axis 1),
    ← M.tOf_mu (Dir.axis 2)]
  rfl

theorem outer_tests : M.LineTests Dir.axes (M.tOf M.mOut) := by
  rw [M.t_outer]
  refine ⟨fun i => ⟨i,rfl⟩, min_le_left _ _, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    refine (min_le_right _ _).trans ?_
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · rcases min_choice (M.ell/2) (min (M.eDir (.axis 0))
      (min (M.eDir (.axis 1)) (M.eDir (.axis 2)))) with h|h
    · exact .inl h
    right
    rw [h]
    rcases min_choice (M.eDir (.axis 0)) (min (M.eDir (.axis 1)) (M.eDir (.axis 2))) with h|h
    · exact ⟨_,⟨0,rfl⟩,h⟩
    rw [h]
    rcases min_choice (M.eDir (.axis 1)) (M.eDir (.axis 2)) with he|he
    · exact ⟨_,⟨1,rfl⟩,he⟩
    · exact ⟨_,⟨2,rfl⟩,he⟩

theorem inner_tests : M.LineTests Dir.rational (M.tOf M.mIn) := by
  have hle : M.tOf M.mIn ≤ M.tOf M.mOut := by unfold tOf; linarith [M.mOut_le_mIn]
  refine ⟨fun i => Dir.axes_rat ⟨i,rfl⟩, hle.trans M.outer_tests.half, ?_, ?_⟩
  · rintro ξ (rfl|⟨q,rfl⟩)
    · exact hle.trans (M.outer_tests.line (.axis 1) ⟨1,rfl⟩)
    · rw [← M.tOf_mu,Dir.fst_affine,Dir.snd_affine]
      unfold tOf
      linarith [M.rat_le_mIn q]
  · obtain ⟨q,hq⟩ := M.sup_rat_attained
    rw [mIn,← hq,tOf_max,show M.tOf (M.μAt 1 q) = M.eDir (.affine q) from
      M.tOf_mu (.affine q)]
    rcases min_choice (M.tOf M.mOut) (M.eDir (.affine q)) with he|he
    · rw [he]
      exact M.outer_tests.tight.imp_right fun ⟨ξ,hξ,ht⟩ => ⟨ξ,Dir.axes_rat hξ,ht⟩
    · exact .inr ⟨_,.inr ⟨q,rfl⟩,he⟩

theorem real_tests (h : ¬ M.irrationalMajority) : M.LineTests Set.univ (M.tOf M.mIn) := by
  refine ⟨fun _ => Set.mem_univ _, M.inner_tests.half, ?_, ?_⟩
  · intro ξ _
    by_cases hr : ξ ∈ Dir.rational
    · exact M.inner_tests.line ξ hr
    cases ξ with
    | vert => exact (hr (.inl rfl)).elim
    | affine a =>
      have hi : ∀ q : ℚ, (q:ℝ) ≠ a := by
        intro q he
        exact hr (.inr ⟨q,congrArg Dir.affine he.symm⟩)
      have he : 2 * M.μAt 1 a ≤ M.cDim + M.fDim := le_of_not_gt fun ha => h ⟨a,hi,ha⟩
      have hem : 2 * (M.μAt 1 a : ℝ) ≤ M.cDim + (M.fDim:ℝ) := by exact_mod_cast he
      have hp := M.pencil_rank (.affine a)
      rw [Dir.fst_affine,Dir.snd_affine] at hp
      linarith [M.inner_tests.half]
  · exact M.inner_tests.tight.imp_right fun ⟨ξ,_,ht⟩ => ⟨ξ,Set.mem_univ _,ht⟩

variable {M} {L : Set Dir} {t : ℝ}

theorem LineTests.nonneg (h : M.LineTests L t) : 0 ≤ t := by
  rcases h.tight with rfl|⟨ξ,_,rfl⟩
  · exact div_nonneg M.ell_nonneg (by norm_num)
  · exact M.eDir_nonneg _

end ThreeSensors.Model

end
