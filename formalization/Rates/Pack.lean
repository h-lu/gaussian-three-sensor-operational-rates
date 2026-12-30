module

public import Rates.AverageCode
public import Solution.Cells
public import Rates.RowRank

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Frame


open MeasureTheory Filter
variable {M : Model} {e n : ℕ} {A : M.Frame e} {K : ℝ}

/-- A finite array at every sensor. The labels can be different finite sets.
The bound on the discrepancy forces exact cancellation of the target shift. -/
structure Pack (A : M.Frame e) (n : ℕ) (K : ℝ) where
  E : Type
  Z : Sensor → Finset E
  f : Sensor → E → M.EquationSpace
  ne : ∀ i, (Z i).Nonempty
  mem : ∀ i, ∀ a ∈ Z i, f i a ∈ M.U i
  size : ∀ i, ∀ a ∈ Z i, ‖A.get i (f i a)‖ ≤ 2^n
  sep : ∀ i, ∀ a ∈ Z i, ∀ b ∈ Z i, ‖A.get i (f i a) - A.get i (f i b)‖ ≤ 1 → a = b
  cancel : ∀ a b : Sensor → E, (∀ i, a i ∈ Z i) → (∀ i, b i ∈ Z i) →
    ‖A.π (∑ i, (f i (a i) - f i (b i)))‖ ≤ 6*K → (∑ i, (f i (a i) - f i (b i))) = 0

variable (P : A.Pack n K)

theorem Pack.diameter (hk : A.Bound K)
    {x y : M.X} {a b : Sensor → P.E} (ha : ∀ i, a i ∈ P.Z i) (hb : ∀ i, b i ∈ P.Z i)
    (he : ∀ i, ‖(2:ℝ)^n • (A.observed i x - A.observed i y) -
      (A.get i (P.f i (a i)) - A.get i (P.f i (b i)))‖ ≤ 2) :
    ‖(2:ℝ)^n • (M.F x - M.F y)‖ ≤ 6 * K := by
  let v := (2:ℝ)^n • (M.F x - M.F y)
  let u i := (2:ℝ)^n • (A.observed i x - A.observed i y) -
    (A.get i (P.f i (a i)) - A.get i (P.f i (b i)))
  let W := ∑ i, (P.f i (a i) - P.f i (b i))
  have eq : ∑ i, A.put i (u i) = M.B v - W := by
    simp only [u,v,W,map_sub,map_smul,A.recover _ _ (P.mem _ _ (ha _)),
      A.recover _ _ (P.mem _ _ (hb _)),Finset.sum_sub_distrib,← Finset.smul_sum,A.sum_put]
  have hp : ‖A.π W‖ ≤ 6*K := by
    have h := congrArg A.π eq
    rw [map_sum,map_sub,A.kill,zero_sub] at h
    rw [← norm_neg,← h]
    exact (norm_sum_three (C := K*2) fun i =>
      (hk.proj i _).trans (mul_le_mul_of_nonneg_left (he i) hk.pos.le)).trans_eq (by ring)
  have hz : W = 0 := P.cancel a b ha hb hp
  have h := congrArg A.read eq
  rw [map_sum,hz,sub_zero,A.inverse] at h
  change ‖v‖ ≤ _
  rw [← h]
  exact (norm_sum_three (C := K*2) fun i =>
    (hk.read i _).trans (mul_le_mul_of_nonneg_left (he i) hk.pos.le)).trans_eq (by ring)

def tail (A : M.Frame e) (i : Sensor) :=
  2 + (M.uDim i+1:ℝ) * ((∫ ω, ‖A.observed i ω.1‖ ∂M.law)+3)

theorem Pack.code (hk : A.Bound K) (hm : M.Valid)
    (w : Sensor → ℕ) (hw : ∀ i, 2^((n+3)*M.uDim i) ≤ 2^(w i) * (P.Z i).card) :
    ∃ L : M.Codes, M.FiniteLengths (M.policy L) ∧
      (∀ x y, M.report L x = M.report L y → ‖(2:ℝ)^n • (M.F x - M.F y)‖ ≤ 6*K) ∧
      ∀ i, M.lengths (M.policy L) i ≤ w i + A.tail i := by
  let := hm.prob
  have hι (i) : Integrable (fun ω : M.Trial => ‖A.observed i ω.1‖) M.law := by
    have hi : Integrable (fun x => ‖A.observed i x‖) M.μ :=
      (((A.localMap i).comp (M.reading i)).toContinuousLinearMap.integrable_comp hm.2.2.1).norm
    exact hi.comp_fst seedLaw
  have hμ (i) : Measurable (fun ω : M.Trial => A.observed i ω.1) :=
    ((A.localMap i).comp (M.reading i)).continuous_of_finiteDimensional.measurable.comp measurable_fst
  choose c hi hc he using fun i => Quantize.average_translate (μ:=M.law)
    (fun ω => A.observed i ω.1) (hμ i) (hι i) (P.ne i) (P.size i) (P.sep i) (hw i)
  let L : M.Codes := fun i => (c i).pull (A.localMap i)
    (A.localMap i).continuous_of_finiteDimensional.measurable
  refine ⟨L,hi,fun x y h => ?_,fun i => (hc i).trans_eq ?_⟩
  · choose a ha b hb ht using fun i => he i (A.observed i x) (A.observed i y) (congrFun h i)
    exact P.diameter hk ha hb ht
  · rw [add_assoc]
    rfl

end ThreeSensors.Model.Frame

end
