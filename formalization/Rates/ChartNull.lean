module

public import Rates.Chart
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

open MeasureTheory Filter

variable {k d : ℕ}

/-- A Borel set meeting each parallel line in at most one point is null.
The hypothesis uses a parametrization so the degenerate chart also works. -/
theorem null_by_lines (S : Set (ChartCoords k d)) (hS : MeasurableSet S)
    (w : ChartCoords k d) (h : ∀ x, Set.Subsingleton {t : ℝ | x + t • w ∈ S}) :
    ∀ᵐ x ∂(volume : Measure (ChartCoords k d)), x ∉ S := by
  have hm : MeasurableSet {p : ChartCoords k d × ℝ | p.1 + p.2 • w ∉ S} :=
    hS.compl.preimage (show Measurable (fun p : ChartCoords k d × ℝ => p.1 + p.2 • w) by fun_prop)
  have ha : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure (ChartCoords k d)),
      x + t • w ∉ S := by
    apply (Measure.ae_ae_comm (p:= fun x t => x + t • w ∉ S) hm).mp
    filter_upwards with x
    rw [ae_iff]
    simpa using (h x).measure_zero volume
  obtain ⟨t,ht⟩ := ha.exists
  have hp := measurePreserving_add_right (volume : Measure (ChartCoords k d)) (t • w)
  exact (show ∀ᵐ x ∂(volume : Measure (ChartCoords k d)), x ∉ S by
    rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable (show MeasurableSet {x | x ∉ S} from hS.compl)]
    exact ht)

theorem measurable_projection {s : Set (ChartCoords k d × Coord k)} (hs : IsClosed s) :
    MeasurableSet {x | ∃ u, (x,u) ∈ s} := by
  have h := (isSigmaCompact_univ.of_isClosed_subset hs (Set.subset_univ _)).image
    continuous_fst
  obtain ⟨C,hc,he⟩ := h
  have hx : {x | ∃ u, (x,u) ∈ s} = Prod.fst '' s := by
    ext x
    simp
  rw [hx,← he]
  exact MeasurableSet.iUnion fun i => (hc i).measurableSet

theorem chart_continuous :
    Continuous (fun z : ChartCoords k d × Coord k => chartMap z.1 z.2) := by
  apply continuous_pi
  intro j
  simp only [chart_apply]
  fun_prop

/-- At x there is an intersection vector with i-th coordinate one,
while the j-th transverse vector is absent from the sum. -/
def badEntry (H : Submodule ℝ (Coord k × Coord d)) (i : Fin k) (j : Fin d) :
    Set (ChartCoords k d) :=
  {x | (∃ u : Coord k, u i = 1 ∧ (u,chartMap x u) ∈ H) ∧
    ¬ ∃ v : Coord k, (v, chartMap x v - Pi.single j 1) ∈ H}

theorem bad_measurable (H : Submodule ℝ (Coord k × Coord d)) (i : Fin k) (j : Fin d) :
    MeasurableSet (badEntry H i j) := by
  let S : Set (ChartCoords k d × Coord k) :=
    {p | p.2 i = 1 ∧ (p.2,chartMap p.1 p.2) ∈ H}
  let T : Set (ChartCoords k d × Coord k) :=
    {p | (p.2,chartMap p.1 p.2 - Pi.single j 1) ∈ H}
  have hs : IsClosed S :=
    (isClosed_eq (show Continuous (fun p : ChartCoords k d × Coord k => p.2 i) by fun_prop)
      continuous_const).inter
      (H.isClosed_of_finiteDimensional.preimage (continuous_snd.prodMk chart_continuous))
  have ht : IsClosed T := H.isClosed_of_finiteDimensional.preimage
    (continuous_snd.prodMk (chart_continuous.sub continuous_const))
  exact (measurable_projection hs).inter (measurable_projection ht).compl

theorem ae_goodEntry (H : Submodule ℝ (Coord k × Coord d)) :
    ∀ᵐ x ∂(volume : Measure (ChartCoords k d)), ∀ i j, x ∉ badEntry H i j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  let f : Coord k →ₗ[ℝ] Coord d :=
    (LinearMap.proj i : Coord k →ₗ[ℝ] ℝ).smulRight (Pi.single j 1)
  obtain ⟨w,hw⟩ := matrix_surj f
  apply null_by_lines _ (bad_measurable H i j) w
  intro x t ht s hs
  by_contra he
  change t ≠ s at he
  obtain ⟨u,hu,hm⟩ := ht.1
  have hw' : matrixToMap k d w u = Pi.single j 1 := by
    rw [hw]
    change u i • Pi.single j (1:ℝ) = _
    rw [hu,one_smul]
  have hline (a : ℝ) : chartMap (x+a • w) u = chartMap x u + a • Pi.single j 1 := by
    change matrixToMap k d (x+a • w) u = matrixToMap k d x u + a • Pi.single j 1
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hw']
  apply hs.2
  refine ⟨(s-t)⁻¹ • u,?_⟩
  apply (H.smul_mem_iff (sub_ne_zero.mpr he.symm)).mp
  rw [Prod.smul_mk,smul_inv_smul₀ (sub_ne_zero.mpr he.symm),smul_sub, map_smul,
    smul_inv_smul₀ (sub_ne_zero.mpr he.symm),hline, sub_smul]
  rw [hline] at hm
  convert hm using 2
  abel

end ThreeSensors

end
