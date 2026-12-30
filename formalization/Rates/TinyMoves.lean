module

public import Rates.Stable

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Shakes


variable (M : Model) (q : ℚ) {i j l : Sensor} (o : Order3 i j l)
include o
theorem tiny {d : ℝ} (hd : 0 < d) :
    ∃ k : ℕ, ∀ n m : ℕ, n = m+k → ∀ v : M.Copies q m o,
      ‖lhs o n v‖ ≤ d ∧ ‖rhs o n v‖ ≤ d ∧ ‖mid o n v‖ ≤ d := by
  obtain ⟨A,hA,ha⟩ := upper_linear (M.move q o)
  obtain ⟨B,hB,hb⟩ := upper_linear (M.move q o.flip)
  obtain ⟨C,hC,hc⟩ := upper_linear (M.move q o.rot)
  obtain ⟨D,hD,hg⟩ := upper_linear (M.splice o.rot)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((A+B+C+D*(A+B))/d) (by norm_num : (1:ℝ)<2)
  let r := ((2:ℝ)^k)⁻¹
  have hr : 0 < r := by unfold r;positivity
  have he : (A+B+C+D*(A+B))*r ≤ d :=
    (mul_inv_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hd).mp hk])
  have h₁ : (A+B)*r ≤ d := le_trans (by apply mul_le_mul_of_nonneg_right _ hr.le; linarith [show 0 < D*(A+B) by positivity]) he
  have h₂ : (C+D*(A+B))*r ≤ d := le_trans (by apply mul_le_mul_of_nonneg_right _ hr.le; linarith) he
  refine ⟨k,fun n m hn v => ?_⟩
  have hpair {d e : ℕ} (u : BoxPoint d m) (w : BoxPoint e m) :
      ‖(BoxPoint.val n u,BoxPoint.val n w)‖ ≤ r := by
    rw [Prod.norm_def]
    exact max_le (BoxPoint.norm_val hn _) (BoxPoint.norm_val hn _)
  have hx (v : M.Shakes q m o) : ‖fstMove o n v‖ ≤ A*r :=
    (ha _).trans (mul_le_mul_of_nonneg_left (hpair _ _) hA.le)
  have hy (v : M.Shakes q m o) : ‖sndMove o n v‖ ≤ B*r :=
    (hb _).trans (mul_le_mul_of_nonneg_left (hpair _ _) hB.le)
  have hz (v : M.Shakes q m o) : ‖endMove o n v‖ ≤ C*r :=
    (hc _).trans (mul_le_mul_of_nonneg_left (hpair _ _) hC.le)
  have hw : ‖combine o n v.1‖ ≤ D*((A+B)*r) := by
    apply (hg _).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    rw [Prod.norm_def,add_mul]
    exact max_le ((hy _).trans (le_add_of_nonneg_left (by positivity)))
      ((hx _).trans (le_add_of_nonneg_right (by positivity)))
  rw [add_mul] at h₁ h₂
  exact ⟨(norm_add_le _ _).trans ((add_le_add (hx _) (hy _)).trans h₁),
    (norm_add_le _ _).trans ((add_le_add (hy _) (hx _)).trans (by linarith)),
    (norm_add_le _ _).trans ((add_le_add (hz _) hw).trans (by linarith))⟩

end ThreeSensors.Model.Shakes

end
