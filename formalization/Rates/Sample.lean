module

public import Rates.CompactCells

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Empirical

open MeasureTheory Filter Real FD
open scoped ENNReal Topology

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]


omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem multiplicities [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    {r : ℝ} (hr : r < ∑ j, w j) :
    ∃ (C : ℝ) (m : J → ℕ), 0 < C ∧ C * r < ∑ j, (m j : ℝ) ∧ ∀ j, (m j : ℝ) ≤ C * w j := by
  let C := ((Fintype.card J:ℝ)+1)/((∑ j, w j)-r)
  have hp : 0 < (∑ j, w j)-r := sub_pos.mpr hr
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,fun j => ⌊C*w j⌋₊,hc,?_,fun j => Nat.floor_le (mul_nonneg hc.le (hw j))⟩
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (Nat.lt_floor_add_one (C*w j)).le
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have he : C * ((∑ j, w j)-r) = (Fintype.card J:ℝ)+1 := div_mul_cancel₀ _ hp.ne'
  linarith

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem copies [Fintype J] (m : J → ℕ) (f : J → V) (hi : Function.Injective f)
    (j : J) (k : Fin (m j)) :
    size (Setoid.ker (fun z : Σ a, Fin (m a) => f z.1)) ⟨j,k⟩ = m j := by
  classical
  let g := fun b : Fin (m j) => (⟨j,b⟩ : Σ a, Fin (m a))
  have he : cell (Setoid.ker (fun z : Σ a, Fin (m a) => f z.1)) ⟨j,k⟩ =
      Finset.univ.image g := by
    ext ⟨a,b⟩
    rw [mem_cell,Finset.mem_image]
    change f j = f a ↔ _
    constructor
    · intro h
      obtain rfl := hi h
      exact ⟨b,Finset.mem_univ _,rfl⟩
    · rintro ⟨b',_,h⟩
      exact congrArg f (congrArg Sigma.fst h)
  have hg : Function.Injective g := fun _ _ h => by simpa [g] using h
  rw [size,he,Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_fin]

theorem sample [Countable J] {S : Set V} (hs : MeasurableSet S)
    (f : V → J) (hf : ∀ j, MeasurableSet {x | f x = j}) {r : ℝ} (hr : 1/2 ≤ r)
    (hlt : r < μ.real S) {g : V → ℝ} (hg : Integrable g μ) (hpos : ∀ x, 0 ≤ g x) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (x : I → V),
      (∀ i, x i ∈ S) ∧ r * avg (fun i => g (x i)) ≤ ∫ z, g z ∂μ ∧
      ∀ i, size (Setoid.ker (fun i => f (x i))) i ≤
        (Fintype.card I : ℝ) * (2 * μ.real {z | f z = f (x i)}) := by
  classical
  have hr' : 0 < r := by linarith
  obtain ⟨T,K,hc,hk,hp,hT⟩ := compact_mass hs f hf hr'.le hlt
  let A := fun j : T => K j.val
  have hA (j : T) : 0 < μ.real (A j) := hp j.val j.property
  have hD : Pairwise (Function.onFun Disjoint A) := fun i j hij => Set.disjoint_left.mpr
    fun _ hx hy => hij (Subtype.ext (((hk _ hx).2).symm.trans (hk _ hy).2))
  choose y hy hval using fun j : T =>
    exists_le_setAverage (s:=A j) (ENNReal.toReal_pos_iff.mp (hA j)).1.ne'
      (measure_ne_top μ _) hg.integrableOn
  have hf' (j : T) : f (y j) = j.val := (hk j.val (hy j)).2
  have hi : Function.Injective (fun j => f (y j)) := by
    intro i j e
    exact Subtype.ext ((hf' i).symm.trans (e.trans (hf' j)))
  rw [Finset.sum_subtype T (p:=fun j => j ∈ T) (fun _ => Iff.rfl)] at hT
  obtain ⟨C,m,hC,hc',hm⟩ := multiplicities (fun j : T => μ.real (A j))
    (fun j => (hA j).le) hT
  let I := Σ j, Fin (m j)
  have he : (Fintype.card I : ℝ) = ∑ j, (m j : ℝ) := by
    simp [I,Fintype.card_sigma]
  rw [← he] at hc'
  have hn : 0 < (Fintype.card I : ℝ) := (mul_pos hC hr').trans hc'
  refine ⟨I,inferInstance,Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn),
    fun i => y i.1,fun i => (hk _ (hy i.1)).1,?_,?_⟩
  · have h₁ (j : T) : (m j : ℝ) * g (y j) ≤ C * ∫ z in A j, g z ∂μ := by
      have h := hval j
      rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ (hA j)] at h
      calc
        _ ≤ C * μ.real (A j) * g (y j) := mul_le_mul_of_nonneg_right (hm j) (hpos _)
        _ ≤ C * ∫ z in A j, g z ∂μ := by
          rw [mul_assoc,mul_comm (μ.real _)]
          exact mul_le_mul_of_nonneg_left h hC.le
    have h₂ := Finset.sum_le_sum (s:=Finset.univ) fun j _ => h₁ j
    rw [← Finset.mul_sum,← integral_iUnion_fintype (s:=A) (fun j => (hc j.val).measurableSet)
      hD (fun _ => hg.integrableOn)] at h₂
    rw [avg,← mul_div_assoc,div_le_iff₀ hn]
    simp only [I,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he' := h₂.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hg (Eventually.of_forall hpos)) hC.le)
    refine (mul_le_mul_of_nonneg_left he' hr'.le).trans ?_
    rw [mul_left_comm,← mul_assoc,mul_comm _ (Fintype.card _ : ℝ)]
    exact mul_le_mul_of_nonneg_right hc'.le (integral_nonneg hpos)
  · rintro ⟨j,k⟩
    rw [copies m _ hi]
    refine (hm j).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hr hC.le]) _ (hA j).le (by positivity)
    exact measureReal_mono (fun z hz => show f z = f (y j) from
      ((hk j.val hz).2).trans (hf' j).symm)

end ThreeSensors.Empirical

end
