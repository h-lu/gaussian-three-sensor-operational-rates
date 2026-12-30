module

public import Rates.Frames
public import Solution.GaussianBound
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Empirical

open MeasureTheory Filter Real FD
open scoped ENNReal Topology

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]


omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem finite_mass [Countable J] {S : Set V} (hs : MeasurableSet S)
    (f : V → J) (hf : ∀ j, MeasurableSet {x | f x = j}) {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < μ.real S) :
    ∃ T : Finset J, r < ∑ j ∈ T, μ.real (S ∩ {x | f x = j}) := by
  let A := fun j => S ∩ {x | f x = j}
  have he : (⋃ j, A j) = S := by
    ext x
    simp [A]
  have hp : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
    Set.disjoint_left.mpr fun _ hx hy => hij (hx.2.symm.trans hy.2)
  have h₁ := (ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top μ S)).mpr hlt
  rw [← he,measure_iUnion hp (fun j => hs.inter (hf j)),tsum_eq_iSup_sum] at h₁
  obtain ⟨T,hT⟩ := lt_iSup_iff.mp h₁
  have hfin : ∑ j ∈ T, μ (A j) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hh := (ENNReal.ofReal_lt_iff_lt_toReal hr hfin).mp hT
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hh
  exact ⟨T,hh⟩

theorem compact_mass [Countable J] {S : Set V} (hs : MeasurableSet S)
    (f : V → J) (hf : ∀ j, MeasurableSet {x | f x = j}) {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < μ.real S) :
    ∃ (T : Finset J) (K : J → Set V), (∀ j, IsCompact (K j)) ∧
      (∀ j, K j ⊆ S ∩ {x | f x = j}) ∧ (∀ j ∈ T, 0 < μ.real (K j)) ∧
      r < ∑ j ∈ T, μ.real (K j) := by
  classical
  obtain ⟨T,hT⟩ := finite_mass hs f hf hr hlt
  let A := fun j => S ∩ {x | f x = j}
  let a := ∑ j ∈ T, μ.real (A j)
  let ε := (a-r)/(T.card+1)
  have ha : r < a := hT
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  choose K hk hc he using fun j =>
    (hs.inter (hf j)).exists_isCompact_lt_add (measure_ne_top μ _)
      (ENNReal.ofReal_pos.mpr hε).ne'
  have hd (j) : μ.real (A j) ≤ μ.real (K j) + ε := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) (he j).le
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε.le] at h
    exact h
  refine ⟨T.filter (fun j => 0 < μ.real (K j)),K,hc,hk,
    fun _ hj => (Finset.mem_filter.mp hj).2,?_⟩
  rw [Finset.sum_filter_of_ne (fun j _ hn => lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))]
  have h := Finset.sum_le_sum (s:=T) fun j _ => hd j
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  have he' : ε * (T.card + 1) = a-r := div_mul_cancel₀ _ (by positivity)
  change a ≤ _ at h
  linarith

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem separate {A B : Set V} (ha : IsCompact A) (hb : IsCompact B)
    {W : Type} [NormedAddCommGroup W] (f : V → W) (hf : Continuous f)
    (h : ∀ x ∈ A, ∀ y ∈ B, f x ≠ f y) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ A, ∀ y ∈ B, 1 < (2:ℝ)^n * ‖f x - f y‖ := by
  by_cases hn : (A ×ˢ B).Nonempty
  · let d (z : V × V) := ‖f z.1 - f z.2‖
    obtain ⟨z,hz,hd⟩ := (ha.prod hb).exists_isMinOn hn
      (show ContinuousOn d _ from ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).norm.continuousOn)
    have hp : 0 < d z := norm_pos_iff.mpr (sub_ne_zero.mpr (h z.1 hz.1 z.2 hz.2))
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/d z) (by norm_num : (1:ℝ)<2)
    filter_upwards [eventually_ge_atTop k] with n hn x hx y hy
    refine ((div_lt_iff₀ hp).mp hk).trans_le (mul_le_mul ?_ ?_ hp.le (by positivity))
    · exact pow_le_pow_right₀ (by norm_num) hn
    · exact hd (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)
  · exact Eventually.of_forall fun _ x hx y hy => (hn ⟨(x,y),hx,hy⟩).elim

theorem refine_labels {U : Type} [Finite U] {W : U → Type}
    (f : V → J) [Countable J] (hf : ∀ j, MeasurableSet {x | f x = j})
    (label : ∀ u, J → W u) (A : U → Submodule ℝ V)
    (he : ∀ u x y, x-y ∈ A u → label u (f x) = label u (f y))
    {S : Set V} (hs : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r) (hlt : r < μ.real S) :
    ∃ T ⊆ S, MeasurableSet T ∧ r < μ.real T ∧
      ∀ᶠ n : ℕ in atTop, ∀ u x, x ∈ T → ∀ y ∈ T,
        (2:ℝ)^n * ‖off (A u) x - off (A u) y‖ ≤ 1 → label u (f x) = label u (f y) := by
  obtain ⟨B,K,hc,hk,_,hB⟩ := compact_mass hs f hf hr hlt
  have hm := fun j => (hc j).measurableSet
  have hd : (B : Set J).PairwiseDisjoint K := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hx hy => hij (((hk _ hx).2).symm.trans (hk _ hy).2)
  refine ⟨⋃ j ∈ B, K j, Set.iUnion₂_subset fun j _ _ hx => (hk j hx).1,
    MeasurableSet.biUnion B.finite_toSet.countable (fun j _ => hm j),?_,?_⟩
  · rwa [measureReal_biUnion_finset hd (fun j _ => hm j)]
  have hh : ∀ᶠ n : ℕ in atTop, ∀ j ∈ B, ∀ k ∈ B, ∀ u, label u j ≠ label u k →
      ∀ x ∈ K j, ∀ y ∈ K k, 1 < (2:ℝ)^n * ‖off (A u) x - off (A u) y‖ := by
    refine B.eventually_all.mpr fun j _ => B.eventually_all.mpr fun k _ =>
      eventually_all.mpr fun u => ?_
    by_cases h : label u j = label u k
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hd' (x) (hx : x ∈ K j) (y) (hy : y ∈ K k) : off (A u) x ≠ off (A u) y := by
      intro eq
      have hz : x-y ∈ A u := by
        rw [← ker_off (A u),LinearMap.mem_ker,map_sub,sub_eq_zero];exact eq
      have he' := he u x y hz
      rw [show f x = j from (hk _ hx).2,show f y = k from (hk _ hy).2] at he'
      exact h he'
    exact (separate (hc j) (hc k) _ (off (A u)).continuous_of_finiteDimensional hd').mono
      fun _ h' _ => h'
  filter_upwards [hh] with n hn u x hx y hy hb
  obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨k,hk',hy⟩ := Set.mem_iUnion₂.mp hy
  rw [show f x = j from (hk _ hx).2,show f y = k from (hk _ hy).2]
  exact by_contra fun hn' => (hn j hj k hk' u hn' x hx y hy).not_ge hb


end ThreeSensors.Empirical

end
