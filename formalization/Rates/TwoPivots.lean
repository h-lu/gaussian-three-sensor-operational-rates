module

public import Rates.OnePivot
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets Metric

variable {m L : ℕ} {v : Rows m}

theorem minor_peak (hp : 0 < minors v) : ∃ i j, minors v = (wedge (v i) (v j)).natAbs := by
  have hv : v ≠ 0 := by rintro rfl; simp [minors,wedge] at hp
  obtain ⟨i,_⟩ := peak hv
  obtain ⟨p,_,he⟩ := Finset.exists_mem_eq_sup _ ⟨(i,i),Finset.mem_univ _⟩
    (fun p : Fin m × Fin m => (wedge (v p.1) (v p.2)).natAbs)
  exact ⟨p.1,p.2,he⟩

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [AddCommGroup V]
  [Module ℝ V] (f : G →ₗ[ℝ] V × V)

theorem row_norm {a b : ℤ} (ha : a.natAbs ≤ L) (hb : b.natAbs ≤ L)
    {D q : ℝ} (hd : D ≠ 0) (hq : (L:ℝ)^2 ≤ (2*q)^2 * |D|) (p : G × G) :
    ‖(L:ℝ) • D⁻¹ • ((a:ℝ) • p.1 - (b:ℝ) • p.2)‖ ≤ 8*q^2 * ‖p‖ := by
  have ha' : |(a:ℝ)| ≤ (L:ℝ) := (natAbs_real _).symm.le.trans (Nat.cast_le.mpr ha)
  have hb' : |(b:ℝ)| ≤ (L:ℝ) := (natAbs_real _).symm.le.trans (Nat.cast_le.mpr hb)
  have h₁ : ‖(a:ℝ) • p.1 - (b:ℝ) • p.2‖ ≤ L*‖p‖ + L*‖p‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul ha' (by rw [Prod.norm_def];exact le_max_left _ _)
      (norm_nonneg _) (by positivity))
      (mul_le_mul hb' (by rw [Prod.norm_def];exact le_max_right _ _)
        (norm_nonneg _) (by positivity))
  have h₂ := (div_le_iff₀ (abs_pos.mpr hd)).mpr hq
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,abs_inv]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ |D|⁻¹)) (by positivity : 0 ≤ (L:ℝ))).trans
  calc
    _ = 2 * ((L:ℝ)^2 / |D|) * ‖p‖ := by ring
    _ ≤ 2 * (2*q)^2 * ‖p‖ := by gcongr
    _ = _ := by ring

theorem two_action (a b : Row) (p : G × G) :
    combine a (f ((b.2:ℝ) • p.1 - (b.1:ℝ) • p.2)) +
    combine b (f ((a.1:ℝ) • p.2 - (a.2:ℝ) • p.1)) =
    ((wedge a b:ℤ):ℝ) • ((f p.1).1 + (f p.2).2) := by
  simp only [combine_apply,map_sub,map_smul,wedge,Int.cast_sub,Int.cast_mul]
  module

theorem plane_lift (hL : 0 < L) (hp : 0 < minors v) (hs : entries v ≤ L)
    (a : Angle) (p : G × G) :
    ∃ x, ‖x‖ ≤ 16 * (pRatio L v:ℝ)^2 * ‖p‖ ∧ action f L v x = mix .plane a f p := by
  obtain ⟨i,j,he⟩ := minor_peak hp
  let D := (wedge (v i) (v j):ℝ)
  have hm : (minors v:ℝ) = |D| := by rw [he,natAbs_real]
  have hd : D ≠ 0 := abs_pos.mp ((Nat.cast_pos.mpr hp).trans_eq hm)
  have hq : (L:ℝ)^2 ≤ (2*(pRatio L v:ℝ))^2 * |D| := by
    rw [← hm];exact_mod_cast (pRatio_prop hp hs).2.2.2
  let x := ((v j).2:ℝ) • p.1 - ((v j).1:ℝ) • p.2
  let y := ((v i).1:ℝ) • p.2 - ((v i).2:ℝ) • p.1
  refine ⟨Pi.single i ((L:ℝ) • D⁻¹ • x) + Pi.single j ((L:ℝ) • D⁻¹ • y),?_,?_⟩
  · apply (norm_add_le _ _).trans
    rw [Pi.norm_single,Pi.norm_single]
    obtain ⟨hi,hj⟩ := max_le_iff.mp (entries_le.mp hs i)
    obtain ⟨hk,hl⟩ := max_le_iff.mp (entries_le.mp hs j)
    exact (add_le_add (row_norm hl hk hd hq p)
      (row_norm hi hj hd hq p.swap)).trans_eq (by rw [show ‖p.swap‖ = ‖p‖ by simp [Prod.norm_def,max_comm]]; ring)
  · rw [map_add,action_single f hL,action_single f hL,map_smul,map_smul,map_smul,map_smul,
      ← smul_add]
    change D⁻¹ • (combine (v i) (f x) + combine (v j) (f y)) = (f p.1).1 + (f p.2).2
    unfold x y
    rw [two_action]
    exact inv_smul_smul₀ hd _

end ThreeSensors.Arrays

end
