module

public import Rates.Likelihood

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Valid

open MeasureTheory Filter Real ProbabilityTheory FD
open scoped ENNReal Topology
variable {M : Model} (hm : M.Valid)
include hm

theorem labels_tail (c : M.Policy) (s : Seeds)
    (hi : Integrable (fun x => M.sumBits c (x,s)) M.μ) :
    ∃ S : Set M.X, MeasurableSet S ∧ (∫ x, M.outside c s S x ∂M.μ) ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, M.LocalAt c s n S := by
  let := hm.1
  let g := fun x => M.sumBits c (x,s)
  have hn (x) : 0 ≤ g x := M.sumBits_nonneg _ _
  have hh : (∫⁻ x, ENNReal.ofReal (g x) ∂M.μ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨d,hd,hg⟩ := exists_pos_setLIntegral_lt_of_measure_lt hh (ε:=1) one_ne_zero
  let r := min d 1
  have hr : 0 < r := lt_min hd one_pos
  have h₁ : r ≤ 1 := min_le_right _ _
  have h₂ := ne_top_of_le_ne_top ENNReal.one_ne_top h₁
  have hr' := ENNReal.toReal_pos hr.ne' h₂
  have h₃ : r.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h₁
  let f := fun x : M.X => M.messages c (x,s)
  have hf : Measurable f := (M.measurable_messages c).comp (measurable_id.prodMk measurable_const)
  have he (u : Sensor) (x y : M.X) (h : x - y ∈ (M.reading u).ker) : f x u = f y u := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at h
    simp only [f,messages,h]
  obtain ⟨S,_,hS,hm',hn'⟩ := Empirical.refine_labels (μ:=M.μ) (W:=fun _ : Sensor => Word)
    f (fun j => hf (measurableSet_singleton _)) (fun i z => z i)
    (fun i => (M.reading i).ker) he MeasurableSet.univ
    (r:=1-r.toReal) (by linarith) (by rw [probReal_univ];linarith)
  refine ⟨S,hS,?_,hn'.mono fun _ h i x hx y hy he => h _ _ hx _ hy (grid_close he)⟩
  have hu : M.μ Sᶜ < r := by
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) h₂,← measureReal_def,measureReal_compl hS,
      probReal_univ]
    linarith
  have hv := hg Sᶜ (hu.trans_le (min_le_left _ _))
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall hn)] at hv
  rw [outside,integral_indicator hS.compl]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1) |>.mp
    (by simpa using hv : ENNReal.ofReal (∫ x in Sᶜ, g x ∂M.μ) < ENNReal.ofReal 1)).le

omit hm in
theorem meas_penalty (c : M.Policy) (b : ℕ) : Measurable (M.penalty c b) := by
  unfold penalty
  fun_prop

omit hm in
theorem meas_paid (c : M.Policy) (p : Triple) : Measurable (M.paidTrial p c) := by
  unfold paidTrial cost
  fun_prop

omit hm in
theorem meas_load (c : M.Policy) (s : Seeds) (b : ℕ) {S : Set M.X} (hs : MeasurableSet S) :
    Measurable (M.loadAt c s b S) := by
  unfold loadAt
  apply Measurable.add ((meas_penalty c b).comp (measurable_id.prodMk measurable_const))
  unfold outside sumBits
  apply Measurable.indicator _ hs.compl
  fun_prop

end ThreeSensors.Model.Valid

end
