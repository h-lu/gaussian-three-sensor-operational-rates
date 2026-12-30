module

public import Rates.HighCollision

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


variable {A B U : Type} [Fintype A]
def rival (w : A → ℝ) (f : A → B) (x : A) : Prop :=
  ∃ y, y ≠ x ∧ w x ≤ w y ∧ f x = f y

omit [Fintype A] in
theorem no_rival {w : A → ℝ} {f : A → B} {x y : A}
    (hx : ¬ rival w f x) (hy : ¬ rival w f y) (he : f x = f y) : x = y := by
  by_contra h
  rcases le_total (w x) (w y) with hle|hle
  · exact hx ⟨y,Ne.symm h,hle,he⟩
  exact hy ⟨x,h,hle,he.symm⟩

theorem avg_sum [Fintype U] (f : U → A → ℝ) :
    avg (fun u => ∑ a, f u a) = ∑ a, avg (fun u => f u a) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem avg_rivals [Fintype U] {w : A → ℝ} (hn : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1)
    (F : U → A → B) {D : ℝ} (hd : 0 < D)
    (hc : ∀ x y, x ≠ y → avg (fun u => flag (F u x = F u y)) ≤ 1/D) (x : A) :
    w x * avg (fun u => flag (rival w (F u) x)) ≤ 1/D := by
  let pay u y := if x = y then (0:ℝ) else w y * flag (F u x = F u y)
  have hp (u y) : 0 ≤ pay u y := by
    unfold pay
    split
    · exact le_rfl
    exact mul_nonneg (hn _) (flag_nn _)
  have he (u) : w x * flag (rival w (F u) x) ≤ ∑ y, pay u y := by
    unfold flag
    split
    next h =>
      obtain ⟨y,hy,hy',he⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (f:=pay u) (fun y _ => hp u y) (Finset.mem_univ y))
      simp only [pay,ite_eq_right (Ne.symm hy),flag,ite_eq_left he,mul_one]
      exact hy'
    rw [mul_zero]
    exact Finset.sum_nonneg fun _ _ => hp _ _
  have hl := avg_mono he
  rw [avg_mul,avg_sum pay] at hl
  refine hl.trans (le_trans (b := ∑ y, w y * (1/D)) ?_ (by rw [← Finset.sum_mul,hw,one_mul]))
  apply Finset.sum_le_sum
  intro y _
  by_cases h : x = y
  · simp only [pay,ite_eq_left h,avg]
    simp only [Finset.sum_const_zero,zero_div]
    exact mul_nonneg (hn _) (by positivity)
  simp only [pay,ite_eq_right h,avg_mul]
  exact mul_le_mul_of_nonneg_left (hc x y h) (hn y)

theorem power_cap {a w b D L : ℝ} {d : ℕ} (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (h : 1 ≤ w*b^d) (hL : 0 < L)
    (hl : L^d ≤ D) (hr : w*a ≤ 1/D) : a ≤ b/L := by
  by_cases hs : L ≤ b
  · exact ha'.trans ((one_le_div hL).mpr hs)
  have h₁ := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ b^d)
  have h₂ : a ≤ b^d/D := by
    rw [one_div,inv_mul_eq_div] at h₁
    exact le_trans (le_mul_of_one_le_left ha h) (by linarith only [h₁])
  refine h₂.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans ?_)
  rw [← div_pow]
  exact pow_le_of_le_one (div_nonneg hb hL.le) ((div_le_one hL).mpr (le_of_not_ge hs)) hd.ne'

theorem rival_score [Fintype U] [Nonempty U] {w : A → ℝ}
    (hn : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1)
    (F : U → A → B) {D : ℝ} (hD : 0 < D)
    (hc : ∀ x y, x ≠ y → avg (fun u => flag (F u x = F u y)) ≤ 1/D) (x : A)
    {b L : ℝ} {d : ℕ} (hd : 0 < d) (hb : 0 ≤ b) (h : 1 ≤ w x*b^d)
    (hL : 0 < L) (hl : L^d ≤ D) :
    avg (fun u => flag (rival w (F u) x)) ≤ b/L :=
  power_cap hd (avg_nonneg fun _ => flag_nn _) (avg_le fun _ => flag_le _)
    hb h hL hl (avg_rivals hn hw F hD hc x)

end ThreeSensors.Projection

end
