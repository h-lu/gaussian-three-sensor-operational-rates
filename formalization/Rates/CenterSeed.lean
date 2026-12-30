module

public import Rates.CenterBound
public import Rates.GoodShifts

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Experiment


open Cross FD Real Empirical MeasureTheory ProbabilityTheory Filter
variable {M : Model} {σ : Equiv.Perm Sensor} (T : M.TestBasis σ) (hm : M.Valid)


theorem objective_measurable (M : Model) (c : M.Policy) (K : ℝ) (b : ℕ) (s : Seeds) :
    Measurable (fun x => M.objective 1 K c b (x,s)) := by
  suffices Measurable (M.objective 1 K c b) from this.comp (measurable_id.prodMk measurable_const)
  unfold objective paidTrial penalty cost
  simp only [Fin.sum_univ_three]
  fun_prop

include hm in
theorem seed :
    ∃ a K C : ℝ, 0 < a ∧ 0 ≤ K ∧ 0 ≤ C ∧ ∀ (r d : ℝ) (S : Set M.X),
    Stable M.μ S r d → ∀ b n l : ℕ, l ≤ n → n ≤ b →
    ((l:ℝ)+3)*a*2^n ≤ (2:ℝ)^b → (∀ p : Index M σ l, ‖T.shifts n p‖ ≤ d) →
    ∀ c s, Integrable (fun x => M.objective 1 K c b (x,s)) M.μ →
    (M.mStar σ + M.remStar σ ≤ 8 ∨ ∀ᵐ x ∂M.μ, M.error c (x,s) ≤ ((2:ℝ)^b)⁻¹) →
    r^2 * (l * log 2 * level M σ - K * (C + (1 + log (2+(l:ℝ))))) ≤
       ∫ x, M.objective 1 K c b (x,s) ∂M.μ := by
  let := hm.1
  obtain ⟨D⟩ := T.scale_exists
  obtain ⟨a,K,ha,hK,h⟩ := lower D hm
  obtain ⟨C,hC,hg⟩ := gaussian_sample hm.2.1
  refine ⟨a,K,C+gridFee M.X,ha,hK,add_nonneg hC (gridFee_pos _),?_⟩
  intro r d S hS b n l hl hn hb hd c s hi he
  let g := fun x => M.objective 1 K c b (x,s)
  have hv := hS.average hd (objective_measurable M c K b s)
    (fun x => M.objective_nonneg (p:=1) zero_le_one hK c b (x,s)) hi
  have hs : ∃ U ⊆ S, MeasurableSet U ∧ r < M.μ.real U ∧
      (M.mStar σ + M.remStar σ ≤ 8 ∨
        ∀ x ∈ U, ∀ p : Index M σ l, M.error c (x+T.shifts n p,s) ≤ ((2:ℝ)^b)⁻¹) := by
    rcases he with he|he
    · exact ⟨S,Set.Subset.rfl,hS.meas,hS.mass,Or.inl he⟩
    obtain ⟨U,hu,hU,hm',he'⟩ := hS.restrict_shifts hd
      (show Measurable fun x => M.error c (x,s) from
        (M.measurable_error c).comp (measurable_id.prodMk measurable_const)) he
    exact ⟨U,hu,hU,hm',Or.inr he'⟩
  obtain ⟨U,hU,hu,hm',he'⟩ := hs
  obtain ⟨I,fi,ne,x,hx,hval,hfull⟩ := hg hu hS.lower hm' hv.finite hv.nonneg n
  let X : T.Experiment := {
    I := I, x := x, c := c, s := s, n := n, l := l, b := b, hl := hl, hn := hn,
    δ := C, hδ := hC, full := hfull }
  have hgood : X.good := he'.imp_right fun e u => e _ (hx u.1) u.2
  have h₁ := sub_le_iff_le_add.mpr (h X hb hgood)
  rw [mix_avg (x:=x) (fun i => hU (hx i)) _ _] at hval
  have hr : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/2).trans hS.lower
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₁ hr).trans hval) hr).trans hv.bound

end ThreeSensors.Model.TestBasis.Experiment

end
