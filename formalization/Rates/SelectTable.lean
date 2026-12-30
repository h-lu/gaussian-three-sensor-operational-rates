module

public import Rates.BadMass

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

open Offsets
variable {n e : ℕ} {a : Kind → ℝ}

theorem small_sum (hn : 2*e+2 ≤ n) (ha : 0 ≤ a) (s : Shape)
    (hr : 0 < levels a s) (he : levels a s ≤ e)
    (μ : Measure G) [μ.IsAddHaarMeasure] (b : ℕ)
    (F : Table (n+n) → G →ₗ[ℝ] E)
    (hC : 0 < C) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ w ∈ tables (n+n) (lim (bits (n+n) b a)) s,
      Room (F w) (levels a s) (C*rho (lim (bits (n+n) b a)) s w)) :
    μ.real (⋃ w ∈ tables (n+n) (lim (bits (n+n) b a)) s, bad (F w) (δ/2^b)) ≤
      δ * (μ.real (ball 0 2) * (3*C)^levels a s * factor n s) := by
  let V := μ.real (ball 0 2)
  have hv : 0 ≤ V := measureReal_nonneg
  let L := lim (bits (n+n) b a)
  let B := δ * V * (3*C)^levels a s / ((2:ℝ)^b)^levels a s
  have hb : 0 ≤ B := by unfold B; positivity
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ w ∈ tables (n+n) L s, B * (rho L s w:ℝ)^e := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hp : 1 ≤ (rho L s w:ℝ) := by exact_mod_cast rho_pos hw
      apply (bad_small (h w hw) (mul_pos hC (zero_lt_one.trans_le hp)) (by positivity) μ).trans
      have h₁ : δ^levels a s ≤ δ := by
        simpa only [pow_one] using pow_le_pow_of_le_one hδ.le hδ' (show 1 ≤ levels a s from hr)
      have h₂ := pow_le_pow_right₀ hp he
      have h₃ := mul_le_mul h₁ h₂ (by positivity) hδ.le
      have h₄ : 0 ≤ V * ((3*C)^levels a s / ((2:ℝ)^b)^levels a s) := by positivity
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₃ h₄).trans_eq ?_)
      · change V * (3*(δ / 2^b) * (C*(rho L s w:ℝ)))^levels a s ≤ _
        simp only [div_pow,mul_pow];exact le_of_eq (by ring)
      · unfold B;ring
    _ ≤ B * (factor n s * ((2:ℝ)^b)^levels a s) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rho_sum_le hn ha b s) hb
    _ = _ := by unfold B V;field_simp

set_option maxRecDepth 4000 in
theorem select_table (hn : 2*e+2 ≤ n) (ha : 0 ≤ a)
    (F : (Kind → ℕ) → Table (n+n) → G →ₗ[ℝ] E)
    (he : ∀ s, levels a s ≤ e)
    (h : ∀ s, ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ w ∈ tables (n+n) (lim k) s,
      Room (F k w) (levels a s) (C*rho (lim k) s w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, ∃ x : G, ‖x‖ ≤ 1 ∧
      ∀ s, 0 < levels a s → ∀ w ∈ tables (n+n) (lim (bits (n+n) b a)) s,
        δ / 2^b < ‖F (bits (n+n) b a) w x‖ := by
  classical
  choose K hk hK using h
  let μ : Measure G := Measure.addHaar
  let S := Finset.univ.filter (fun s => 0 < levels a s)
  have hS (s : Shape) : s ∈ S ↔ 0 < levels a s := by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  let g (s : Shape) := μ.real (ball 0 2) * (3*K s)^levels a s * factor n s
  let D := 1 + ∑ s ∈ S, g s
  have hp : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_ne_top
  have hh : 0 < D := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun s _ => ?_)
    exact mul_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg (by linarith [hk s]) _))
      (Nat.cast_nonneg _)
  let δ := min 1 (μ.real (ball 0 1) / D)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hp hh)
  refine ⟨δ,hδ,fun b => ?_⟩
  let k := bits (n+n) b a
  let T (s : Shape) := ⋃ w ∈ tables (n+n) (lim k) s, bad (F k w) (δ / 2^b)
  have ht : μ.real (⋃ s ∈ S, T s) < μ.real (ball 0 1) := by
    refine (measureReal_biUnion_finset_le _ _).trans_lt ?_
    calc
      _ ≤ ∑ s ∈ S, δ * g s := Finset.sum_le_sum fun s hs =>
        small_sum hn ha s ((hS s).mp hs) (he s) μ b (F k) (hk s)
          hδ (min_le_left _ _) (hK s k)
      _ < δ * D := by rw [← Finset.mul_sum];unfold D; linarith
      _ ≤ _ := (le_div_iff₀ hh).mp (min_le_right _ _)
  have hu : ¬ ball 0 1 ⊆ ⋃ s ∈ S, T s := by
    intro hu
    have hv : (⋃ s ∈ S, T s) ⊆ ball 0 1 :=
      Set.iUnion₂_subset fun s _ => Set.iUnion₂_subset fun w _ => Set.inter_subset_left
    exact ht.not_ge (measureReal_mono hu (measure_ne_top_of_subset hv measure_ball_ne_top))
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hu
  refine ⟨x,by simpa [mem_ball] using (mem_ball.mp hx).le,fun s hs w hw => ?_⟩
  exact lt_of_not_ge fun hm => hx' (Set.mem_iUnion₂.mpr
    ⟨s,(hS s).mpr hs,Set.mem_iUnion₂.mpr ⟨w,hw,hx,hm⟩⟩)

end ThreeSensors.Arrays

end
