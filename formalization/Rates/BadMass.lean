module

public import Rates.Room
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Metric MeasureTheory
variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {C δ : ℝ} {f : G →ₗ[ℝ] E}

def bad (f : G →ₗ[ℝ] E) (δ : ℝ) := ball (0:G) 1 ∩ {x | ‖f x‖ ≤ δ}

theorem bad_small (h : Room f r C) (hC : 0 < C) (hδ : 0 < δ)
    (μ : Measure G) [μ.IsAddHaarMeasure] :
    μ.real (bad f δ) ≤ μ.real (ball 0 2) * (3*δ*C)^r := by
  obtain ⟨j,hj,he⟩ := h
  let n := ⌊1/(3*δ*C)⌋₊
  have hn : (n:ℝ) * (3*δ*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have hn' : 1 ≤ ((n+1:ℕ):ℝ) * (3*δ*C) := by
    push_cast
    exact ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le
  let t (i : Mesh r (n+1)) := j (Mesh.point (3*δ) i)
  have ht (i) : ‖t i‖ ≤ 1 := by
    apply (hj _).trans
    have h₁ : ‖Mesh.point (3*δ) i‖ ≤ 3*δ*n := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
      change ‖3*δ*((i a).val:ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ (i a).isLt)) (by positivity)
    exact (mul_le_mul_of_nonneg_left h₁ hC.le).trans ((by ring : C*(3*δ*n) =
      (n:ℝ) * (3*δ*C)).trans_le hn)
  let S (i : Mesh r (n+1)) := (fun x => t i + x) ⁻¹' bad f δ
  have hs (i) : S i ⊆ ball 0 2 := by
    intro x hx
    have hx' : t i + x ∈ ball 0 1 := hx.1
    rw [mem_ball,dist_zero_right] at hx' ⊢
    have he' := norm_sub_le (t i+x) (t i)
    rw [add_sub_cancel_left] at he'
    linarith [ht i]
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have ha : ‖f (t a+x)‖ ≤ δ := hx.2
    have hb : ‖f (t b+x)‖ ≤ δ := hy.2
    have hl : 3*δ ≤ ‖f (t a) - f (t b)‖ :=
      (Mesh.spacing (by positivity : 0 < 3*δ) hab).trans (he _ _)
    have hh := norm_sub_le (f (t a+x)) (f (t b+x))
    rw [map_add,map_add,add_sub_add_right_eq_sub] at hh
    rw [map_add] at ha hb
    linarith
  have hm (i) : MeasurableSet (S i) := by
    have hb : MeasurableSet (bad f δ) := measurableSet_ball.inter
      (measurableSet_le f.continuous_of_finiteDimensional.norm.measurable measurable_const)
    exact hb.preimage (measurable_const.add measurable_id)
  have hu : (⋃ i, S i) ⊆ ball 0 2 := Set.iUnion_subset hs
  have hk := measureReal_mono (μ:=μ) hu measure_ball_ne_top
  rw [measureReal_iUnion_fintype hd hm
    (fun i => measure_ne_top_of_subset (hs i) measure_ball_ne_top)] at hk
  simp only [S,measureReal_def,measure_preimage_add,Finset.sum_const,Finset.card_univ,
    card_mesh,nsmul_eq_mul,Nat.cast_pow] at hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (3*δ*C)^r))
  rw [mul_comm (((n+1:ℕ):ℝ)^r),mul_assoc,← mul_pow]
  exact le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ hn')

end ThreeSensors.Arrays

end
