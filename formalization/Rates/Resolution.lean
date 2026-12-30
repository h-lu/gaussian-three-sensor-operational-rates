module

public import Rates.Generations

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {m d k b n g : ℕ} {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    [Nonempty I] [Nonempty J] [Nonempty Z]
    {Q : Board (Axis m b I) (Axis m b J) Z m d k}


theorem allowance (m d k g : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ 103*unitFee m ≤ C*log 2 ∧ fixedFee m d k g ≤ C*log (203/202) := by
  have hp : 0 < log (203/202) := log_pos (by norm_num)
  refine ⟨max 0 (max (103*unitFee m / log 2) (fixedFee m d k g / log (203/202))),
    le_max_left _ _,(div_le_iff₀ log_two_pos).mp (le_max_of_le_right (le_max_left _ _)),
    (div_le_iff₀ hp).mp (le_max_of_le_right (le_max_right _ _))⟩

theorem Filled.induct (hf : Q.Filled g) (hdim : m+k ≤ 8) (hn : n ≤ b) {C : ℝ}
    (hc : 0 ≤ C) (hc₀ : 103*unitFee m ≤ C*log 2)
    (hc₁ : fixedFee m d k g ≤ C*log (203/202)) :
    h (Q.cells 0) (Q.cells n ⊓ Q.labels) ≤
      C*log (2+(n:ℝ)) + (n+3:ℝ)^2 * (4*unitFee m)*avg Q.loss := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hw : 0 ≤ 4*unitFee m*avg Q.loss :=
      mul_nonneg (mul_nonneg (by norm_num) (unit_nn m)) (avg_nonneg Q.loss_nn)
    by_cases h : 100 ≤ n
    · have hl : step n < n := by unfold step;omega
      have ht := ih _ hl (hl.le.trans hn)
      have hu := hf.scale hdim hn h
      have hq := h_triangle (Q.cells 0) (Q.cells (step n)) (Q.cells n ⊓ Q.labels)
      have hh := h_mono (Q.cells 0)
        (show Q.cells (step n) ⊓ (Q.cells n ⊓ Q.labels) ≤ Q.cells (step n) ⊓ Q.labels from
          inf_le_inf le_rfl inf_le_right)
      have hle : (step n:ℝ)+1 ≤ n := by exact_mod_cast hl
      have hs : ((step n:ℝ)+3)^2 + (n+3:ℝ) ≤ (n+3:ℝ)^2 := by nlinarith
      linarith only [ht,hu,hq,hh,mul_le_mul_of_nonneg_right hs hw,
        mul_le_mul_of_nonneg_left (step_ratio h) hc,hc₁]
    have hl : (n+3:ℝ) ≤ 103 := by exact_mod_cast (show n+3 ≤ 103 by omega)
    apply le_trans (h_list _ _ (fun i T ht hd => Q.coarse_list i ht hd))
    rw [count_eq]
    refine le_add_of_le_of_nonneg (((mul_le_mul_of_nonneg_right hl (unit_nn _)).trans hc₀).trans
      (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by simp)) hc)) ?_
    rw [mul_assoc]
    exact mul_nonneg (sq_nonneg _) hw

theorem Filled.finest (hf : Q.Filled g) (hdim : m+k ≤ 8) {C : ℝ}
    (hc : 0 ≤ C) (hc₀ : 103*unitFee m ≤ C*log 2)
    (hc₁ : fixedFee m d k g ≤ C*log (203/202)) :
    h (Q.cells 0) Q.labels ≤
      C*log (2+(b:ℝ)) + (b+3:ℝ)^2 * (4*unitFee m)*avg Q.loss := by
  have ht : Q.cells b = ⊤ := top_unique fun p t _ => by
    change Q.block b p = Q.block b t
    rw [block,block,hf.a,hf.bval]
    exact Prod.ext (bin_full _ _) (bin_full _ _)
  have hh := hf.induct hdim le_rfl hc hc₀ hc₁
  rwa [ht,top_inf_eq] at hh

end ThreeSensors.Cross.Board

end
