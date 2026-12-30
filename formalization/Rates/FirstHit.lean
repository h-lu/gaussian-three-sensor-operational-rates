module

public import Solution.TranslateCode

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Hits


variable {E : Type} {B T : Finset E} {S : E → Finset E} {w : E → ℝ}
  {D : ℕ}

theorem first [DecidableEq E] (hB : B.Nonempty) (hS : ∀ x ∈ B, S x ⊆ T)
    (hp : ∀ x ∈ B, (S x).Nonempty)
    (hD : ∀ x ∈ B, T.card ≤ D * (S x).card) (hw : ∀ x, 0 ≤ w x) :
    ∃ t, (∃ x ∈ B, t ∈ S x) ∧ (∑ x ∈ B, w x) ≤
      D * ∑ x ∈ B, if t ∈ S x then w x else 0 := by
  classical
  obtain ⟨a,ha⟩ := hB
  obtain ⟨v,hv⟩ := hp _ ha
  have ht : T.Nonempty := ⟨v,hS _ ha hv⟩
  let f t := ∑ x ∈ B, if t ∈ S x then w x else 0
  obtain ⟨t,_,hmax⟩ := Finset.exists_max_image T f ht
  have hj (x : E) (hx : x ∈ B) :
      (T.card:ℝ) * w x ≤ D * ∑ y ∈ T, if y ∈ S x then w x else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hS x hx),
      Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x hx) (hw _)
  have hh := Finset.sum_le_sum hj
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm] at hh
  have hh' := Finset.sum_le_sum hmax
  rw [Finset.sum_const,nsmul_eq_mul] at hh'
  have hl : (∑ x ∈ B, w x) ≤ D * f t := by
    apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ) from Nat.cast_pos.mpr ht.card_pos)
    rw [mul_left_comm]
    exact hh.trans (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _))
  by_cases h : ∃ x ∈ B, t ∈ S x
  · exact ⟨t,h,hl⟩
  · push Not at h
    have hz : f t = 0 := Finset.sum_eq_zero (fun x hx => ite_eq_right (h x hx))
    rw [hz,mul_zero] at hl
    exact ⟨v,⟨a,ha,hv⟩,hl.trans (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun x _ => by split <;> simp [hw]))⟩

theorem schedule [Nonempty E] (hS : ∀ x ∈ B, S x ⊆ T)
    (hp : ∀ x ∈ B, (S x).Nonempty)
    (hD : ∀ x ∈ B, T.card ≤ D * (S x).card) (hw : ∀ x, 0 ≤ w x) :
    ∃ (t : ℕ → E) (r : E → ℕ), (∀ x ∈ B, t (r x) ∈ S x) ∧
      (∑ x ∈ B, w x * r x) ≤ D * ∑ x ∈ B, w x := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · exact ⟨fun _ => Classical.arbitrary E,fun _ => 0,by simp⟩
    obtain ⟨a,⟨z,hz,ha⟩,hle⟩ := first hb hS hp hD hw
    let C := B.filter fun x => a ∉ S x
    have hc : C ⊂ B := ⟨Finset.filter_subset _ _,fun h => (Finset.mem_filter.mp (h hz)).2 ha⟩
    obtain ⟨t,r,ht,hr⟩ := ih C hc (fun _ hx => hS _ (hc.1 hx))
      (fun _ hx => hp _ (hc.1 hx)) (fun _ hx => hD _ (hc.1 hx))
    let r' x := if a ∈ S x then 0 else r x + 1
    refine ⟨fun n => Nat.casesOn n a t,r',?_,?_⟩
    · intro x hx
      by_cases h : a ∈ S x
      · rw [show r' x = 0 from ite_eq_left h]; exact h
      · rw [show r' x = r x + 1 from ite_eq_right h]; exact ht x (Finset.mem_filter.mpr ⟨hx,h⟩)
    · have he : (∑ x ∈ B, w x * r' x) = (∑ x ∈ C, w x * r x) + ∑ x ∈ C, w x := by
        rw [← Finset.sum_add_distrib,Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : a ∈ S x <;> simp [r',h,mul_add]
      have hf : (∑ x ∈ B, if a ∈ S x then w x else 0) + (∑ x ∈ C, w x) =
          ∑ x ∈ B, w x := by
        rw [← Finset.sum_filter]
        exact Finset.sum_filter_add_sum_filter_not _ _ _
      have hu := Finset.sum_le_sum_of_subset_of_nonneg hc.1 (f:=w) (fun x _ _ => hw x)
      rw [he]
      nlinarith only [hr,hle,hu,congrArg ((D:ℝ) * ·) hf]

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finite_expectation {f : Ω → E} (hf : Measurable f) (hb : ∀ z, f z ∈ B)
    (g : E → ℝ) :
    Integrable (fun z => g (f z)) μ ∧
    (∫ z, g (f z) ∂μ) = ∑ x ∈ B, μ.real {z | f z = x} * g x := by
  classical
  let F x := Set.indicator {z | f z = x} (fun _ => g x)
  have hm (x) : MeasurableSet {z | f z = x} := hf (measurableSet_singleton _)
  have hi (x) (_ : x ∈ B) : Integrable (F x) μ := (integrable_const _).indicator (hm x)
  have he : (fun z => g (f z)) = (fun z => ∑ x ∈ B, F x z) := by
    funext z
    rw [Finset.sum_eq_single (f z)]
    · simp [F]
    · intro x _ hx
      simp [F,Ne.symm hx]
    · exact fun h => (h (hb z)).elim
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (integral_indicator (hm x)).trans (by rw [setIntegral_const,smul_eq_mul])

theorem mean [Nonempty E] {f : Ω → E} (hf : Measurable f) (hb : ∀ z, f z ∈ B)
    (hS : ∀ x ∈ B, S x ⊆ T) (hp : ∀ x ∈ B, (S x).Nonempty)
    {k : ℕ} (hD : ∀ x ∈ B, T.card ≤ 2^k * (S x).card) :
    ∃ (t : ℕ → E) (r : E → ℕ), (∀ x ∈ B, t (r x) ∈ S x) ∧
      Integrable (fun z => (↑(r (f z) / 2^k : ℕ) : ℝ)) μ ∧
      (∫ z, (↑(r (f z) / 2^k : ℕ) : ℝ) ∂μ) ≤ 1 := by
  let w x := μ.real {z | f z = x}
  have hw : ∀ x, 0 ≤ w x := fun _ => measureReal_nonneg
  obtain ⟨t,r,ht,hr⟩ := schedule hS hp hD hw
  obtain ⟨hi,he⟩ := finite_expectation (μ:=μ) hf hb (fun x => (↑(r x / 2^k : ℕ) : ℝ))
  refine ⟨t,r,ht,hi,?_⟩
  have h1 : ∑ x ∈ B, w x = 1 := by
    simpa [w] using (finite_expectation (μ:=μ) hf hb (fun _ => 1)).2.symm
  rw [h1,mul_one] at hr
  rw [he]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(2^k : ℕ))
  rw [Finset.sum_mul,one_mul]
  refine le_trans (Finset.sum_le_sum ?_) hr
  intro x _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self (r x) (2^k)) (hw x)


end ThreeSensors.Hits

end
