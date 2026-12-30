module

public import Rates.Sample

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Empirical

open MeasureTheory Filter Real FD
open scoped ENNReal Topology

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]


open ProbabilityTheory Gaussian

def digit (n : ℕ) (x : V) := Quantize.round ((2:ℝ)^n • off ⊥ x)

@[fun_prop] theorem measurable_digit (n : ℕ) : Measurable (digit (V:=V) n) :=
  Quantize.round_measurable.comp
    ((measurable_const (a:=(2:ℝ)^n)).smul (off (⊥ : Submodule ℝ V)).continuous_of_finiteDimensional.measurable)

theorem grid_mass [IsGaussian μ] (hs : μ.support = Set.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : V), 2 * μ.real {x | digit n x = digit n z} *
      exp (n * log 2 * finrank ℝ V) ≤ exp C := by
  obtain ⟨A,B,hA,hB,h⟩ := test_bound (μ:=μ) ⊤ (by simpa using hs)
  rw [dim_top] at h
  obtain ⟨K,hK,hk⟩ := lower_linear (off (⊥ : Submodule ℝ V))
    (LinearMap.ker_eq_bot.mp (ker_off _))
  refine ⟨2*B + A*K^2,by positivity,fun n z => ?_⟩
  let S := {x | digit n x = digit n z}
  have hm : MeasurableSet S := (measurable_digit n) (measurableSet_singleton _)
  let r : ℝ := n * log 2 * finrank ℝ V
  let g (x : V) := test (finrank ℝ V) A n ‖x-z‖
  have hg : Integrable g μ := integrable_test (by fun_prop) _ hA _
  have he (x : V) (hx : x ∈ S) : exp (r - A * K^2) ≤ g x := by
    have hd := grid_close (I:=V) (n:=n) (X:=off ⊥) (i:=x) (j:=z) hx
    rw [← map_sub] at hd
    have hu : (2:ℝ)^n * ‖x-z‖ ≤ K := by
      refine (mul_le_mul_of_nonneg_left (hk _) (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right hK.le hd
    apply exp_le_exp.mpr
    change r - A*K^2 ≤ (finrank ℝ V : ℝ) * (log 2 * n) - A * ((2 : ℝ)^(n:ℝ))^2 * ‖x-z‖^2
    rw [rpow_natCast]
    unfold r
    have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) hA
    rw [mul_pow] at hu'
    linarith
  have hi := setIntegral_mono_on (integrable_const (μ:=μ) (exp (r - A*K^2))).integrableOn
    hg.integrableOn hm he
  rw [setIntegral_const,smul_eq_mul] at hi
  have hb := hi.trans ((setIntegral_le_integral hg
    (Eventually.of_forall fun _ => (test_pos _ _ _ _).le)).trans (h n z))
  calc
    _ = 2 * (μ.real S * exp (r - A*K^2)) * exp (A*K^2) := by
      change 2 * μ.real S * exp r = _
      rw [mul_assoc 2,mul_assoc 2,mul_assoc (μ.real S),← exp_add,sub_add_cancel]
    _ ≤ exp (2*B + A*K^2) := by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2*B)]) (exp_pos _).le

omit [BorelSpace V] [IsProbabilityMeasure μ] in
theorem grid_prior {C : ℝ}
    (hc : ∀ (n : ℕ) (z : V), 2 * μ.real {x | digit n x = digit n z} *
      exp (n * log 2 * finrank ℝ V) ≤ exp C)
    {I : Type} [Fintype I] [Nonempty I] {n : ℕ} {x : I → V}
    (hx : ∀ i, size (Setoid.ker (fun i => digit n (x i))) i ≤
      (Fintype.card I : ℝ) * (2 * μ.real {z | digit n z = digit n (x i)})) :
    n * log 2 * finrank ℝ V ≤ H (grid n (fun i => off ⊥ (x i))) + C := by
  let P := Setoid.ker fun i => digit n (x i)
  let r : ℝ := n * log 2 * finrank ℝ V
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hh (i : I) : log (size P i) ≤ log (Fintype.card I) + C - r := by
    rw [le_sub_iff_add_le,← exp_le_exp,exp_add,exp_add,exp_log (size_pos P i),exp_log hn]
    refine (mul_le_mul_of_nonneg_right (hx i) (exp_pos _).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc n (x i)) hn.le
  change r ≤ H P + C
  rw [H]
  linarith [avg_le hh]

theorem gaussian_sample [IsGaussian μ] (hμ : μ.support = Set.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set V}, MeasurableSet S → ∀ {r : ℝ}, 1/2 ≤ r →
      r < μ.real S → ∀ {g : V → ℝ}, Integrable g μ → (∀ x, 0 ≤ g x) → ∀ n : ℕ,
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (x : I → V),
        (∀ i, x i ∈ S) ∧ r * avg (fun i => g (x i)) ≤ ∫ z, g z ∂μ ∧
        n * log 2 * finrank ℝ V ≤ H (grid n (fun i => off ⊥ (x i))) + C := by
  obtain ⟨C,hC,h⟩ := grid_mass hμ
  refine ⟨C,hC,?_⟩
  intro S hs r hr hlt g hg hp n
  obtain ⟨I,fi,ne,x,hx,he,hf⟩ := sample hs (digit n)
    (fun a => (measurable_digit n) (measurableSet_singleton a)) hr hlt hg hp
  exact ⟨I,fi,ne,x,hx,he,grid_prior h hf⟩

end ThreeSensors.Empirical

end
