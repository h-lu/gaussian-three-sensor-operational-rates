module

public import Rates.Fibers

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

theorem mu_bdd : BddAbove (Set.range fun q : ℚ => M.μAt 1 q) := by
  refine ⟨M.cDim, ?_⟩
  rintro _ ⟨q,rfl⟩
  exact M.μAt_le_c 1 q

theorem sup_rat_attained :
    ∃ q : ℚ, M.μAt 1 q = sSup (Set.range fun r : ℚ => M.μAt 1 r) :=
  Nat.sSup_mem (Set.range_nonempty _) M.mu_bdd

theorem mOut_le_mIn : M.mOut ≤ M.mIn := le_max_left _ _

theorem rat_le_mIn (q : ℚ) : (M.μAt 1 q : ℝ) ≤ M.mIn := by
  apply le_max_of_le_right
  exact_mod_cast le_csSup M.mu_bdd (Set.mem_range_self q)

theorem half_le_mOut : ((M.cDim : ℝ) + M.fDim) / 2 ≤ M.mOut := le_max_left _ _

theorem mIn_le {a : ℝ} (h : M.mOut ≤ a) (hr : ∀ q : ℚ, (M.μAt 1 q : ℝ) ≤ a) :
    M.mIn ≤ a := by
  obtain ⟨q, hq⟩ := M.sup_rat_attained
  exact max_le h (hq ▸ hr q)

theorem eq_of_no_exception (h : ¬ ∃ q, M.Exception q) : M.mIn = M.mOut := by
  refine le_antisymm (M.mIn_le le_rfl ?_) M.mOut_le_mIn
  intro q
  by_cases h0 : q = 0
  · subst q
    simp only [Rat.cast_zero, mOut]
    exact le_max_of_le_right (le_max_left _ _)
  by_cases h1 : q = 1
  · subst q
    simp only [Rat.cast_one, mOut]
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hn : 2 * M.μAt 1 q ≤ M.cDim + M.fDim :=
    le_of_not_gt fun he => h ⟨q,h0,h1,he⟩
  exact le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by rw [mul_comm]; exact_mod_cast hn)) M.half_le_mOut

theorem mOut_of_majority {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (ht : M.cDim + M.fDim ≤ 2 * M.μAt 1 t) :
    M.mOut = ((M.cDim : ℝ) + M.fDim)/2 := by
  have small : ∀ s a : ℝ, 1 * a - t*s ≠ 0 →
      (M.μAt s a : ℝ) ≤ ((M.cDim : ℝ) + M.fDim) / 2 := by
    intro s a hne
    have aux := M.μAt_add_le hne
    have : M.μAt s a * 2 ≤ M.cDim + M.fDim := by omega
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by exact_mod_cast this)
  exact max_eq_left (max_le (small 1 0 (by simpa using h0))
    (max_le (small 0 1 (by simp)) (small 1 1 (by simpa using sub_ne_zero.mpr h1.symm))))

variable {M} {q : ℚ}

theorem Exception.nonzero (h : M.Exception q) : (q : ℝ) ≠ 0 := by exact_mod_cast h.1

theorem Exception.nonunit (h : M.Exception q) : (q : ℝ) ≠ 1 := by exact_mod_cast h.2.1

theorem Exception.mu (h : M.Exception q) : M.μAt 1 q = finrank ℝ (M.Z 1 q) :=
  M.μAt_eq h.nonzero h.nonunit

theorem Exception.majority (h : M.Exception q) :
    (M.cDim : ℝ) + M.fDim < 2 * (M.μAt 1 q : ℝ) := by exact_mod_cast h.2.2

theorem Exception.outer_eq (h : M.Exception q) :
    M.mOut = ((M.cDim : ℝ) + M.fDim)/2 :=
  M.mOut_of_majority h.nonzero h.nonunit h.2.2.le

theorem Exception.other (h : M.Exception q) {t : ℝ} (ht : (q:ℝ) ≠ t) :
    2 * M.μAt 1 t < M.cDim + M.fDim := by
  have aux := M.μAt_add_le (s:=1) (t:=q) (a:=1) (b:=t)
    (by simpa using sub_ne_zero.mpr ht.symm)
  have := h.2.2
  omega

theorem Exception.unique (h : M.Exception q) {r : ℚ} (hr : M.Exception r) : q = r := by
  by_contra hne
  exact (h.other (t:=r) (by exact_mod_cast hne)).not_ge hr.2.2.le

theorem Exception.no_irrational (h : M.Exception q) : ¬ M.irrationalMajority := by
  rintro ⟨t,ht,ht'⟩
  exact (h.other (ht q)).not_ge ht'.le

theorem Exception.inner_eq (h : M.Exception q) : M.mIn = M.μAt 1 q := by
  refine le_antisymm (M.mIn_le ?_ ?_) (M.rat_le_mIn q)
  · rw [h.outer_eq]
    linarith [h.majority]
  · intro r
    by_cases heq : q = r
    · rw [heq]
    have := h.other (t:=r) (by exact_mod_cast heq)
    have := h.2.2
    exact_mod_cast (show M.μAt 1 r ≤ M.μAt 1 q by omega)

theorem Exception.gap_formula (h : M.Exception q) :
    M.gap = ((2 * M.μAt 1 q - (M.cDim + M.fDim) : ℕ) : ℝ) := by
  rw [gap, h.inner_eq, h.outer_eq, Nat.cast_sub h.2.2.le]
  push_cast
  ring

theorem Exception.gap_pos (h : M.Exception q) : 0 < M.gap := by
  rw [gap, h.inner_eq, h.outer_eq]
  linarith [h.majority]

theorem gap_eq_zero (M : Model) : M.gap = 0 ↔ ¬ ∃ q, M.Exception q := by
  constructor
  · rintro he ⟨q,h⟩
    exact h.gap_pos.ne' he
  · intro hn
    simp [gap, M.eq_of_no_exception hn]

end ThreeSensors.Model

end
