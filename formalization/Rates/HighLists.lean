module

public import Rates.HighProbe

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


namespace Probe
variable {G A : Type} [AddCommGroup G] [Fintype A] [Nonempty A] [Fintype G]
  {f : A → G} {n : ℕ} {e : ℝ}

/-- A finite distribution of lists, uniform over the design index. -/
structure Family (f : A → G) (n : ℕ) (e : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  P : I → Probe f n
  bound : ∀ x : G, ∀ v : Option A → ℝ, (∀ a, 0 ≤ v a) →
    avg (fun i => v ((P i).pick x)) ≤ 2 * avg (fun a => v (some a)) + e * v none

attribute [instance] Family.fin Family.ne

theorem build (hf : Fintype.card A ≤ 2*(imageOf f).card) (n : ℕ) :
    Nonempty (Family f n ((1-density f)^n)) := by
  induction n with
  | zero =>
    refine ⟨⟨Unit,fun _ => empty f,fun x v hv => ?_⟩⟩
    rw [avg_const,pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (avg_nonneg fun _ => hv _))
  | succ n ih =>
    obtain ⟨B⟩ := ih
    refine ⟨⟨G × B.I,fun u => push u.1 (B.P u.2),fun x v hv => ?_⟩⟩
    let R := 2 * avg (fun a => v (some a)) + (1-density f)^n * v none
    rw [avg_prod]
    have h (u : G) : avg (fun i => v ((push u (B.P i)).pick x)) ≤
        if x-u ∈ imageOf f then v (some (Function.invFun f (x-u))) else R := by
      by_cases h : x-u ∈ imageOf f
      · simp only [push,h,ite_true,avg_const,le_refl]
      simp only [push,h,ite_false]
      exact B.bound x v hv
    refine (avg_mono h).trans ((choose_one hf v hv x R).trans_eq ?_)
    rw [pow_succ]
    unfold R
    ring

omit [Nonempty A] [Fintype G] in
theorem Family.weaken (B : Family f n e) {d : ℝ} (h : e ≤ d) :
    Nonempty (Family f n d) := by
  refine ⟨⟨B.I,B.P,fun x v hv => ?_⟩⟩
  exact (B.bound x v hv).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (hv _)))

open Real
omit [Nonempty A] in
theorem miss (f : A → G) (k : ℕ) (hn : (k:ℝ) ≤ n * density f) :
    (1-density f)^n ≤ 1 / (2:ℝ)^k := by
  have he : 1-density f ≤ exp (-density f) := by linarith only [add_one_le_exp (-density f)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (density_le _)) he n).trans ?_
  rw [← exp_nat_mul,mul_neg,exp_neg,one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have h₁ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  refine (pow_le_pow_left₀ (by norm_num) h₁ _).trans ?_
  rw [← exp_nat_mul,mul_one]
  exact exp_le_exp.mpr hn

theorem lists (hf : Fintype.card A ≤ 2*(imageOf f).card)
    (k : ℕ) (hn : 2*k*Fintype.card G ≤ n*Fintype.card A) :
    Nonempty (Family f n (1/(2:ℝ)^k)) := by
  obtain ⟨B⟩ := build hf n
  refine B.weaken (miss f k ?_)
  rw [density,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h : k*Fintype.card G ≤ n*(imageOf f).card := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc,mul_left_comm 2 n]
    exact hn.trans (Nat.mul_le_mul_left _ hf)
  exact_mod_cast h
end Probe

end ThreeSensors.Projection

end
