module

public import Rates.RadixSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor

variable {M : Model} {q : ℚ} {r : ℕ} (C : M.CycleFactor q r)


open Radix Radix.Design MeasureTheory
variable (k : Fin r)

theorem scaled_local (h : M.Exception q) :
    ∃ f : ∀ i, Vec (M.m i) →ₗ[ℝ] Coords 1,
      (∀ x, ∑ i, (Radix.coeff q i:ℝ) * f i (M.reading i x) 0 = 0) ∧
      ∀ x, C.component k (M.F x) =
        (q.num:ℝ) * (f 0 (M.reading 0 x) 0 - f 1 (M.reading 1 x) 0) := by
  obtain ⟨p,hp,he⟩ := C.local_read h
  let t : Sensor → ℝ := ![1,1,-1]
  let f (i : Sensor) : Vec (M.m i) →ₗ[ℝ] Coords 1 :=
    LinearMap.pi (fun _ => (t i / (Radix.coeff q i:ℝ)) • ((LinearMap.proj k).comp (p i)))
  have hv (i x) : (Radix.coeff q i:ℝ) * f i x 0 = t i * p i x k := by
    change (Radix.coeff q i:ℝ) * (t i / (Radix.coeff q i:ℝ) * p i x k) = _
    have hn : (Radix.coeff q i:ℝ) ≠ 0 := by exact_mod_cast Radix.nonzero h.1 h.2.1 i
    field_simp
  refine ⟨f,fun x => ?_,fun x => ?_⟩
  · simp only [hv,Fin.sum_univ_three,← hp,Pi.add_apply]
    simp [t]
  have h0 := hv 0 (M.reading 0 x)
  have h1 := hv 1 (M.reading 1 x)
  change (q.num:ℝ) * _ = 1 * _ at h0
  change (↑(-(q.den:ℤ)):ℝ) * _ = 1 * _ at h1
  rw [Int.cast_neg,Int.cast_natCast] at h1
  have hq : (q.den:ℝ) * (q:ℝ) = q.num := by exact_mod_cast Rat.den_mul_eq_num q
  rw [C.component_eval,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -h0 - (q:ℝ) * h1 - f 1 (M.reading 1 x) 0 * hq

theorem scalar_code (h : M.Exception q) (hm : M.Valid) (D : Design q) :
    ∃ H : ℝ, ∀ b : ℕ, ∃ L : M.Codes, M.Budget L (linearBudget D.rate b H) ∧
      ∀ x y, M.report L x = M.report L y →
      (2:ℝ)^b * ‖C.component k (M.F x - M.F y)‖ ≤ |(q.num:ℝ)| * 4 := by
  let := hm.prob
  obtain ⟨f,hf,ht⟩ := C.scaled_local k h
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt (max 1 (limit q)) (by norm_num : (1:ℝ)<2)
  let X i := (f i).comp (M.reading i)
  have hi (i) : Integrable (fun ω : M.Trial => ‖X i ω.1‖) M.law :=
    ((X i).toContinuousLinearMap.integrable_comp hm.2.2.1).norm.comp_fst seedLaw
  obtain ⟨H,hH⟩ := Finite.bddAbove_range (fun i => (g:ℝ) + 3 + D.gainAt i + 1 + 2 +
    (↑(1:ℕ)+1:ℝ)*((∫ ω : M.Trial, ‖X i ω.1‖ ∂M.law)+3))
  refine ⟨H,fun b => ?_⟩
  choose c hι hc he using fun i => Quantize.average_translate (μ:=M.law)
    (fun ω => X i ω.1) ((X i).continuous_of_finiteDimensional.measurable.comp measurable_fst)
    (hi i) (D.ne i (D.depth b)) (fun _ => D.size_shift g b)
    (fun _ _ _ _ => separated (lt_of_le_of_lt (le_max_left _ _) hg)) (D.space g b i)
  let L := fun i => (c i).pull (f i) (f i).continuous_of_finiteDimensional.measurable
  refine ⟨L,⟨hι,fun i => (hc i).trans ?_⟩,fun x y hxy => ?_⟩
  · have hh := hH (Set.mem_range_self i)
    change (g:ℝ) + 3 + D.gainAt i + 1 + 2 + (↑(1:ℕ)+1:ℝ)*((∫ ω, ‖X i ω.1‖ ∂M.law)+3) ≤ H at hh
    unfold linearBudget
    linarith [D.width_le g b i]
  choose a ha d hd hh using fun i => he i (X i x) (X i y) (congrFun hxy i)
  let Y (i : Sensor) := (2:ℝ)^(b+g) * (X i x 0 - X i y 0)
  have hy : ∑ i, (Radix.coeff q i:ℝ) * Y i = 0 := by
    convert congrArg (fun z : ℝ => (2:ℝ)^(b+g)*z) (hf x) using 1
    · rw [← sub_zero (∑ i, (Radix.coeff q i:ℝ)*f i (M.reading i x) 0),← hf y,← Finset.sum_sub_distrib,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Y,X,LinearMap.comp_apply]
      ring
    · ring
  have hs := D.shrink (lt_of_le_of_lt (le_max_right _ _) hg) Y hy ha hd fun i =>
    (norm_le_pi_norm _ 0).trans (hh i)
  rw [map_sub,ht,ht,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (Nat.le_add_right b g)) (abs_nonneg _))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (abs_nonneg (q.num:ℝ)))
  rw [← abs_mul,← abs_of_pos (by positivity : (0:ℝ)<2^(b+g)),← abs_mul]
  apply congrArg abs
  simp only [Y,X,LinearMap.comp_apply]
  ring

end ThreeSensors.Model.CycleFactor

end
