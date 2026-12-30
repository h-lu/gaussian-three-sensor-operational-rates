module

public import Rates.HarmonicTotal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Valid


open MeasureTheory Filter Real TestBasis.Experiment
open scoped Topology ENNReal
variable {M : Model} {q : ℚ} (hm : M.Valid) (h : M.Exception q) (hq : harmonic q)
include hm h hq


variable {p : Triple} {σ : Equiv.Perm Sensor}
omit hm h hq in
theorem total_part (M : Model) (hp : 0 ≤ p) (ho : decreasing p σ) :
    ∃ (u : Triple) (a : ℝ), 0 ≤ u ∧ decreasing u σ ∧ 0 ≤ a ∧
      M.price M.mIn p σ = M.price M.mOut u σ + a * M.b111 M.mIn ∧
      ∀ v, cost p v = cost u v + a * cost 1 v := by
  obtain ⟨hi,hj⟩ := ho
  by_cases he : p (σ 0) ≤ p (σ 1) + p (σ 2)
  · let a := p (σ 1) + p (σ 2) - p (σ 0)
    let u := fun i => p i - a
    have ha : 0 ≤ a := sub_nonneg.mpr he
    have hu : decreasing u σ := ⟨sub_le_sub_right hi _,sub_le_sub_right hj _⟩
    have hv : 0 ≤ u := by
      have h₂ : 0 ≤ u (σ 2) := by unfold u a;linarith
      intro i
      rcases (Order3.of_perm σ).cases i with rfl|rfl|rfl
      · exact (h₂.trans hu.2).trans hu.1
      · exact h₂.trans hu.2
      exact h₂
    refine ⟨u,a,hv,hu,ha,?_,fun v => ?_⟩
    · have he₁ : u (σ 0) - u (σ 1) - u (σ 2) = 0 := by unfold u a;ring
      have he₂ : u (σ 1) + u (σ 2) - u (σ 0) = 0 := by unfold u a;ring
      dsimp only [price]
      rw [he₁,he₂,max_self,max_eq_right (by linarith : p (σ 0) - p (σ 1) - p (σ 2) ≤ 0),
        max_eq_left ha,min_eq_right (by linarith : p (σ 0) - p (σ 1) ≤ p (σ 2)),
        min_eq_right (by linarith : u (σ 0) - u (σ 1) ≤ u (σ 2))]
      unfold u
      ring
    simp only [cost,u,Pi.one_apply,one_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    ring
  refine ⟨p,0,hp,⟨hi,hj⟩,le_rfl,?_,fun v => by ring⟩
  simp only [price,max_eq_right (by linarith : p (σ 1) + p (σ 2) - p (σ 0) ≤ 0),
    zero_mul,add_zero]

theorem low_price (hd : M.chi q ≤ 8) (hp : 0 ≤ p) (ho : decreasing p σ) :
    M.harmonicBounds p σ := by
  obtain ⟨u,a,hu,hu',ha,he,hc⟩ := total_part M hp ho
  obtain ⟨B,hB,hb⟩ := hm.harmonic_total h hq
  obtain ⟨C,hC,hl⟩ := hm.projected_lower hu hu'
  obtain ⟨K,hK,hk⟩ := hm.bounded_price h.no_irrational hp ho
  refine ⟨C+a*B+K,by positivity,?_⟩
  filter_upwards [hb,hk,eventually_ge_atTop 0] with b hb' hk' h₀
  constructor
  · refine le_iInf fun c => le_iInf fun hf => ENNReal.ofReal_le_ofReal ?_
    rw [he,hc]
    have hg := one_log h₀
    linarith only [hl b h₀ c hf.1 hf.2,
      mul_le_mul_of_nonneg_left (hb' c hf.1 hf.2 (Or.inl hd)) ha,
      mul_le_mul_of_nonneg_left hg hC,mul_nonneg hK (zero_le_one.trans hg)]
  exact ((hm.uniform_finite p b).1.trans hk').trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_add_of_nonneg_left (by positivity))))

theorem low (hd : M.chi q ≤ 8) :
    M.allEqual M.inner ∧
      ∀ p : Triple, 0 ≤ p → ∀ perm, decreasing p perm → M.harmonicBounds p perm :=
  ⟨hm.low_inner h hq hd,fun _ hp _ ho => hm.low_price h hq hd hp ho⟩

omit hq in
theorem equivalence :
    (M.full M.AlmostSure = M.inner ∧ M.sequential M.AlmostSure = M.inner) ↔ harmonic q :=
  ⟨fun he => by by_contra hn;exact h.not_equal (hm.nonharmonic h hn) he.1,hm.ae_inner h⟩

end ThreeSensors.Model.Valid

end
