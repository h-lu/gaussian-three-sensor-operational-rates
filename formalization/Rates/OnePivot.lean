module

public import Rates.StandardMap

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets Metric
variable {m L : ℕ} {v : Rows m} {a : Angle}

theorem natAbs_real (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem peak (hv : v ≠ 0) : ∃ i, entries v = mag (v i) := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp hv
  exact (Finset.exists_mem_eq_sup _ ⟨i,Finset.mem_univ _⟩ (fun j => mag (v j))).imp
    fun _ h => h.2

def Pivot (v : Rows m) (a : Angle) : Prop :=
  ∃ (i : Fin m) (k : ℝ), k ≠ 0 ∧ |k| = entries v ∧
    (v i).1 = k * a.1 ∧ (v i).2 = k * a.2

theorem pivot_unit (hv : v ≠ 0) : ∃ a ∈ sphere (0:Angle) 1, Pivot v a := by
  obtain ⟨i,hi⟩ := peak hv
  let k := (entries v:ℝ)
  have hk : 0 < k := by unfold k; exact_mod_cast Nat.pos_of_ne_zero (mt entries_eq_zero.mp hv)
  let p := ((v i).1,(v i).2)
  let b : Angle := ((p.1:ℝ),(p.2:ℝ))
  have hb : ‖b‖ = k := by
    simp only [Prod.norm_def,b,Real.norm_eq_abs,k,hi,mag,Nat.cast_max,natAbs_real,p]
  refine ⟨k⁻¹ • b,?_,i,k,hk.ne',abs_of_pos hk,?_,?_⟩
  · rw [mem_sphere,dist_zero_right,norm_smul,hb,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hk.ne']
  · exact (mul_inv_cancel_left₀ hk.ne' b.1).symm
  · exact (mul_inv_cancel_left₀ hk.ne' b.2).symm

theorem pivot_axis (hv : v ≠ 0) (hs : ∀ i, (v i).2 = 0) : Pivot v (1,0) := by
  obtain ⟨i,hi⟩ := peak hv
  have hk : |((v i).1:ℝ)| = entries v := by simp [hi,mag,hs]
  have hp : (0:ℝ) < entries v := by exact_mod_cast Nat.pos_of_ne_zero (mt entries_eq_zero.mp hv)
  exact ⟨i,(v i).1,abs_pos.mp (hp.trans_eq hk.symm),hk,by simp,by simp [hs]⟩

theorem ratio_bound (h : v ≠ 0) (hs : entries v ≤ L) :
    (L:ℝ) ≤ (2*(ratio L v:ℝ)^2) * (entries v:ℝ) := by
  have hp := Nat.pos_of_ne_zero (mt entries_eq_zero.mp h)
  have hq : 1 ≤ ratio L v := Nat.div_pos hs hp
  have h₁ : L ≤ 2*(ratio L v)^2 * entries v := by
    apply (Nat.lt_div_mul_add (a:=L) hp).le.trans
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right _ (show ratio L v + 1 ≤ 2 * ratio L v ^ 2 by nlinarith)
  exact_mod_cast h₁

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [AddCommGroup V]
  [Module ℝ V] (f : G →ₗ[ℝ] V × V)

def action (L : ℕ) (v : Rows m) : (Fin m → G) →ₗ[ℝ] V :=
  ∑ i, (combine (v i)).comp (f.comp ((L:ℝ)⁻¹ • LinearMap.proj i))

theorem action_apply (L : ℕ) (v : Rows m) (y : Fin m → G) :
    action f L v y = ∑ i, combine (v i) (f ((L:ℝ)⁻¹ • y i)) := by
  simp [action,LinearMap.sum_apply]

theorem action_single (hL : 0 < L) (v : Rows m) (i : Fin m) (y : G) :
    action f L v (Pi.single i ((L:ℝ) • y)) = combine (v i) (f y) := by
  rw [action_apply,Finset.sum_eq_single i,Pi.single_eq_same,inv_smul_smul₀ (by positivity)]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem line_lift (hL : 0 < L) (hv : v ≠ 0) (hs : entries v ≤ L) (ha : Pivot v a)
    (p : G × G) :
    ∃ x, ‖x‖ ≤ 16 * (ratio L v:ℝ)^2 * ‖p‖ ∧ action f L v x = mix .line a f p := by
  obtain ⟨i,k,hk,he,h₁,h₂⟩ := ha
  refine ⟨Pi.single i ((L:ℝ) • k⁻¹ • p.1),?_,?_⟩
  · rw [Pi.norm_single,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs,abs_inv,← mul_assoc,← div_eq_mul_inv]
    have hb := ratio_bound hv hs
    rw [← he] at hb
    have hw := (div_le_iff₀ (abs_pos.mpr hk)).mpr hb
    exact mul_le_mul (hw.trans (by nlinarith [sq_nonneg (ratio L v:ℝ)]))
      (by rw [Prod.norm_def];exact le_max_left _ _) (norm_nonneg _) (by positivity)
  · rw [action_single f hL,combine_apply,h₁,h₂,map_smul]
    change (k*a.1) • k⁻¹ • (f p.1).1 + (k*a.2) • k⁻¹ • (f p.1).2 =
      a.1 • (f p.1).1 + a.2 • (f p.1).2
    simp only [← mul_smul,mul_comm k,mul_assoc,inv_mul_cancel₀ hk,mul_one]

end ThreeSensors.Arrays

end
