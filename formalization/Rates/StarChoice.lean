module

public import Rates.PrefixRanks

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

theorem e_axis (i : Sensor) : M.eDir (.axis i) =
    M.rd (M.H ⊔ M.Ni i) - M.rd M.H := by rw [eDir,M.E_axis]

theorem axis_bounds (i : Sensor) :
    M.eDir (.axis i) ≤ M.kap i - M.qi i ∧
    M.kap i ≤ M.rd M.H + M.eDir (.axis i) ∧
    M.w i - M.g i ≤ M.ell - M.eDir (.axis i) := by
  rw [M.e_axis]
  have h₀ : M.Hi i ≤ M.H ⊓ M.Ni i := le_inf inf_le_right (M.Hi_le_Ni i)
  have h₁ : M.H ⊔ M.Ni i ≤ M.U i ⊔ M.H :=
    sup_le le_sup_right (inf_le_left.trans le_sup_left)
  have h₂ := M.rd_diminish h₁ M.Nplus
  rw [sup_assoc,sup_eq_right.mpr M.H_le_Nplus,
    sup_eq_right.mpr (sup_le M.H_le_Nplus (show M.Ni i ≤ M.Nplus from inf_le_right))] at h₂
  unfold kap qi w g ell
  refine ⟨?_,?_,by linarith⟩
  · linarith [M.rd_submod M.H (M.Ni i),M.rd_mono h₀]
  · linarith [M.rd_mono (show M.Ni i ≤ M.H ⊔ M.Ni i from le_sup_right)]

theorem axis_other (i : Sensor) {ξ : Dir} (h : ξ ≠ Dir.axis i) :
    M.w i - M.g i ≤ M.eDir ξ := by
  have h₁ := M.rd_diminish (show M.H ≤ M.U i ⊔ M.H from le_sup_right) (M.E ξ)
  rw [sup_right_comm,M.sup_E_axis i ξ h,sup_assoc,sup_eq_left.mpr M.H_le_Nplus] at h₁
  exact h₁

theorem v_le_g (i : Sensor) : M.v i ≤ M.g i := M.rd_mono le_sup_left
theorem g_le_w (i : Sensor) : M.g i ≤ M.w i := M.rd_mono (sup_le_sup_left M.H_le_Nplus _)
theorem qi_le (i : Sensor) : M.qi i ≤ M.rd M.H := M.rd_mono inf_le_right
theorem qi_le_kap (i : Sensor) : M.qi i ≤ M.kap i := M.rd_mono (M.Hi_le_Ni i)

theorem br_H_le {L : Set Dir} {t : ℝ} (ht : M.LineTests L t) (u : ℝ) :
    M.br L u M.H + u ≤ M.rd M.H + t := by
  rcases ht.tight with rfl|⟨ξ,hξ,rfl⟩
  · have hp := M.br_plane L u M.H
    rw [sup_eq_right.mpr M.H_le_Nplus] at hp
    unfold ell
    linarith [M.br_zero L u M.H]
  · unfold eDir
    linarith [M.br_line u M.H ξ hξ]

theorem br_H_eq {L : Set Dir} {t : ℝ} (ht : M.LineTests L t) (u : ℝ)
    (htu : t ≤ u) (hut : u ≤ M.ell - t) :
    M.br L u M.H + u = M.rd M.H + t := by
  refine le_antisymm (M.br_H_le ht u) ?_
  rw [← sub_le_iff_le_add, le_br_iff]
  refine ⟨by linarith,fun ξ hξ => ?_,?_⟩
  · have h := ht.line ξ hξ
    unfold eDir at h
    linarith
  · rw [sup_eq_right.mpr M.H_le_Nplus]
    unfold ell at hut
    linarith

theorem br_Hi_le {L : Set Dir} {t : ℝ} (ht : M.LineTests L t) (u : ℝ) (i : Sensor) :
    M.br L u (M.Hi i) + u ≤ M.kap i := by
  have h := M.br_line u (M.Hi i) _ (ht.coord i)
  rw [M.E_axis,sup_eq_right.mpr (M.Hi_le_Ni i)] at h
  exact h

theorem br_of_Hi {L : Set Dir} {u : ℝ} (i : Sensor)
    (h1 : u ≤ M.kap i - M.qi i) (h2 : M.qi i + 2*u ≤ M.rd M.Nplus)
    (h3 : ∀ ξ ∈ L, ξ ≠ Dir.axis i → u ≤ M.eDir ξ)
    (A : M.Space) (hA : A ≤ M.Hi i) : M.br L u A = M.rd A := by
  refine le_antisymm (M.br_zero L u A) (le_br_iff.mpr ⟨le_rfl,?_,?_⟩)
  · intro ξ hξ
    by_cases he : ξ = Dir.axis i
    · subst ξ
      rw [M.E_axis,sup_eq_right.mpr (hA.trans (M.Hi_le_Ni i))]
      have hd : M.rd A ≤ M.qi i := M.rd_mono hA
      unfold kap at h1
      linarith
    · have hd := M.rd_diminish (hA.trans (show M.Hi i ≤ M.H from inf_le_right)) (M.E ξ)
      have he' := h3 _ hξ he
      unfold eDir at he'
      linarith
  · rw [sup_eq_right.mpr (hA.trans (inf_le_right.trans M.H_le_Nplus))]
    exact (add_le_add (M.rd_mono hA) le_rfl).trans h2

/-- Conditions ensuring simultaneous tightness for one price chamber. -/
structure ChosenStar (L : Set Dir) (t : ℝ) (i : Sensor) (heavy : Bool) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  fixed : ∀ A ≤ M.Hi i, M.br L u A = M.rd A
  doubled : min (M.g i + u) (M.w i) + M.qi i = min (M.w i + M.qi i) (M.g i + M.kap i)
  single : heavy = true → u ≤ M.w i - M.v i
  total : heavy = false → M.br L u M.H + u = M.rd M.H + t

theorem choose_star {L : Set Dir} {t : ℝ} (ht : M.LineTests L t) (i : Sensor)
    (heavy : Bool) : ∃ u, M.ChosenStar L t i heavy u := by
  let z := min (M.w i - M.g i) (M.kap i - M.qi i)
  let u := if heavy then z else max t z
  obtain ⟨h₁,h₂,h₃⟩ := M.axis_bounds i
  have he := ht.line _ (ht.coord i)
  have ht2 := ht.half
  have hz0 : 0 ≤ z := le_min (sub_nonneg.mpr (M.g_le_w i)) (sub_nonneg.mpr (M.qi_le_kap i))
  have hz1 : z ≤ M.w i - M.g i := min_le_left _ _
  have hz2 : z ≤ M.kap i - M.qi i := min_le_right _ _
  have hu : u = z ∨ u = t := by
    unfold u
    split
    · exact Or.inl rfl
    · exact (max_choice _ _).symm
  have hzu : z ≤ u := by unfold u;split <;> simp
  have hk : u ≤ M.kap i - M.qi i := by rcases hu with e|e <;> linarith
  have hplane : M.qi i + 2*u ≤ M.rd M.Nplus := by
    have hn : M.ell = M.rd M.Nplus - M.rd M.H := rfl
    rcases hu with e|e
    · linarith
    · linarith [M.qi_le i]
  refine ⟨u,hz0.trans hzu,M.br_of_Hi i hk hplane ?_,?_,?_,?_⟩
  · intro ξ hξ hn
    rcases hu with e|e
    · rw [e]
      exact hz1.trans (M.axis_other _ hn)
    · rw [e]
      exact ht.line _ hξ
  · rcases min_choice (M.w i - M.g i) (M.kap i - M.qi i) with hw|hw
    · change z = _ at hw
      rw [min_eq_right (by linarith : M.w i ≤ M.g i + u),min_eq_left (by linarith)]
    · change z = _ at hw
      rw [min_eq_left (by linarith : M.g i + u ≤ M.w i),min_eq_right (by linarith)]
      linarith
  · intro hb
    have : u = z := by simp [u,hb]
    linarith [M.v_le_g i]
  · intro hb
    apply M.br_H_eq ht
    · simp [u,hb]
    · rcases hu with e|e <;> linarith

end ThreeSensors.Model

end
