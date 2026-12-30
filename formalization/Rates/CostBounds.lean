module

public import Rates.AllReal
public import Rates.Sandwich
public import Solution.PriceSequence

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


open MeasureTheory Asymptotics Filter
open scoped ENNReal

variable {M : Model} {p a : Triple} {σ : Equiv.Perm Sensor}

theorem Valid.uniform_finite (hm : M.Valid) (p : Triple) (b : ℝ) :
    M.operationalCost p b ≤ M.uniformCost p b ∧ M.uniformCost p b < ⊤ := by
  let := hm.prob
  constructor
  · exact le_iInf fun c => le_iInf fun h =>
      iInf₂_le c (show M.FiniteLengths c ∧ M.MSE b c from ⟨h.1,h.2.mse⟩)
  obtain ⟨c,hf,hu⟩ := hm.uniform_exists b
  exact lt_of_le_of_lt (iInf₂_le c (show M.FiniteLengths c ∧ M.AlmostSure b c from
    ⟨hf,hu.almostSure⟩)) ENNReal.ofReal_lt_top

theorem uniform_le (hp : 0 ≤ p) {c : M.Policy} {b : ℝ}
    (hf : M.FiniteLengths c) (hu : M.AlmostSure b c) {t : Triple}
    (h : ∀ i, M.lengths c i ≤ a i * b + t i) :
    M.uniformCost p b ≤ ENNReal.ofReal (b * cost p a + cost p t) := by
  rw [← cost_smul,← cost_add]
  refine le_trans (iInf₂_le c (show M.FiniteLengths c ∧ M.AlmostSure b c from ⟨hf,hu⟩))
    (ENNReal.ofReal_le_ofReal (cost_mono hp ?_))
  intro i
  simpa [mul_comm] using h i

theorem full.uniform_bound (hp : 0 ≤ p) (ha : a ∈ M.full M.AlmostSure) :
    ∃ u : ℝ → ℝ, u =o[atTop] (id : ℝ → ℝ) ∧ ∀ᶠ b in atTop,
      M.uniformCost p b ≤ ENNReal.ofReal (b * cost p a + |u b|) := by
  obtain ⟨_,t,ht,h⟩ := ha
  refine ⟨fun b => cost p (fun i => t i b),?_,?_⟩
  · simp only [cost,Fin.sum_univ_three]
    exact (((ht 0).const_mul_left (p 0)).add ((ht 1).const_mul_left (p 1))).add
      ((ht 2).const_mul_left (p 2))
  filter_upwards [h] with b hb
  obtain ⟨c,hf,hu,hl⟩ := hb
  exact (uniform_le hp hf hu (t:=fun i => t i b) (a:=a) hl).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_abs_self _)))

theorem Valid.bounded_price (hm : M.Valid) (hn : ¬ M.irrationalMajority)
    (hp : 0 ≤ p) (h : decreasing p σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop,
      M.uniformCost p b ≤ ENNReal.ofReal (b * M.price M.mIn p σ + C) := by
  obtain ⟨z,u,hf,he⟩ := hm.price_witness (M.real_tests hn) h
  obtain ⟨K,hK,hk⟩ := hf.overhead hm
  refine ⟨cost p (fun _ => K),cost_nonneg hp (fun _ => hK),?_⟩
  filter_upwards [hk] with b hb
  obtain ⟨c,hg,hu,hl⟩ := hb
  rw [← he]
  exact uniform_le hp hg hu.almostSure hl

theorem Valid.bounds (hm : M.Valid) (hp : 0 ≤ p) (h : decreasing p σ) :
    M.costBounds p σ := by
  refine ⟨fun b _ => hm.uniform_finite p b,?_⟩
  obtain ⟨B,hB,hb⟩ := hm.lower_at_cost hp h
  by_cases hn : M.irrationalMajority
  · obtain ⟨a,ha,he⟩ := (hm.inner_price hp h).1
    obtain ⟨u,hu,ht⟩ := full.uniform_bound hp (hm.inner_ae ha)
    refine ⟨B,u,hB,hu,fun hn' => (hn' hn).elim,?_⟩
    rw [he] at ht
    exact ((eventually_ge_atTop 0).mono hb).and ht
  obtain ⟨C,hC,hc⟩ := hm.bounded_price hn hp h
  refine ⟨max B C,fun _ => C,hB.trans (le_max_left _ _),isLittleO_const_id_atTop C,
    fun _ => Eventually.of_forall fun _ => (abs_of_nonneg hC).trans_le (le_max_right _ _),?_⟩
  filter_upwards [hc,eventually_ge_atTop 0] with b hu h₀
  rw [abs_of_nonneg hC]
  exact ⟨(ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_max_left _ _) _)).trans (hb b h₀),hu⟩

end ThreeSensors.Model

end
