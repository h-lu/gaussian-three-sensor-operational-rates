module

public import Rates.Cloud

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Valid

open MeasureTheory Filter Real ProbabilityTheory FD
open scoped ENNReal Topology
variable {M : Model} (hm : M.Valid)
include hm


theorem transfer :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : M.Policy) (b : ℕ) (g : M.Trial → ℝ) (a : ℝ),
    Integrable g M.law → (∀ ω, 0 ≤ g ω) →
    (∀ X : M.Cloud, X.c = c → X.b = b → X.δ = C → a ≤ avg (fun i => g (X.trial i))) →
    a ≤ ∫ ω, g ω ∂M.law := by
  let := hm.1
  obtain ⟨C,hC,hg⟩ := Empirical.gaussian_sample hm.2.1
  refine ⟨C,hC,?_⟩
  intro c b g a hi hp hl
  unfold law at hi ⊢
  rw [integral_prod_symm g hi]
  suffices (∫ _ : Seeds, a ∂seedLaw) ≤ ∫ s, ∫ x, g (x,s) ∂M.μ ∂seedLaw by simpa using this
  refine integral_mono_ae (integrable_const a) hi.integral_prod_right ?_
  filter_upwards [hi.prod_left_ae] with s hs
  have ht : Tendsto (fun r : ℝ => r*a) (𝓝[<] 1) (𝓝 a) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (a:=1) (s := Set.Iio (1 : ℝ)) tendsto_id).mul_const a
  refine le_of_tendsto ht ?_
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, (1:ℝ)/2 < r :=
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hr,self_mem_nhdsWithin] with r hr hr'
  let f := fun x : M.X => M.messages c (x,s)
  have hf : Measurable f := (M.measurable_messages c).comp (measurable_id.prodMk measurable_const)
  have he (u : Sensor) (x y : M.X) (h : x - y ∈ (M.reading u).ker) : f x u = f y u := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at h
    simp only [f,messages,h]
  obtain ⟨S,_,hS,hm',hn⟩ := Empirical.refine_labels (μ:=M.μ) (W:=fun _ : Sensor => Word)
    f (fun j => hf (measurableSet_singleton _)) (fun i z => z i)
    (fun i => (M.reading i).ker) he MeasurableSet.univ
    (by linarith : 0 ≤ r) (by simpa using (show r < 1 from hr'))
  obtain ⟨n,hn,hn'⟩ := (hn.and (eventually_ge_atTop b)).exists
  obtain ⟨I,fi,ne,x,hx,hval,hfull⟩ := hg hS hr.le hm' hs (fun x => hp (x,s)) n
  let X : M.Cloud := {
    I := I, c := c, s := s, x := x, n := n, b := b, hb := hn', δ := C, hδ := hC
    full := hfull
    localize := fun i j k h => hn i (x j) (hx j) (x k) (hx k) (grid_close h) }
  exact (mul_le_mul_of_nonneg_left (hl X rfl rfl rfl) (by linarith : 0 ≤ r)).trans hval

theorem mean_penalty {b : ℕ} {c : M.Policy} (he : M.MSE b c) :
    Integrable (M.penalty c b) M.law ∧
      (∫ ω, M.penalty c b ω ∂M.law) ≤ 2 + ∫ x, ‖x‖ ∂M.μ := by
  let := hm.prob
  have hi : Integrable (fun x : M.Trial => ‖x.1‖) M.law := hm.2.2.1.norm.comp_fst seedLaw
  have hv := he.1.const_mul (((2:ℝ)^b)^2)
  have ho : Integrable (fun ω : M.Trial => 1 + ‖ω.1‖) M.law := (integrable_const (μ:=M.law) (1:ℝ)).add hi
  refine ⟨ho.add hv,?_⟩
  unfold penalty
  rw [integral_add ho hv,integral_add (integrable_const _) hi,integral_const_mul]
  have hs : ((2:ℝ)^b)^2 * ∫ ω, M.error c ω ^ 2 ∂M.law ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ ((2:ℝ)^b)^2)).trans_eq ?_
    rw [← Real.rpow_natCast (2:ℝ) b,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    push_cast
    ring_nf
    simp
  have hn : (∫ z : M.Trial, ‖z.1‖ ∂M.law) = ∫ x, ‖x‖ ∂M.μ := by
    simpa [law] using (integral_fun_fst (μ:=M.μ) (ν:=seedLaw) (fun x => ‖x‖))
  rw [hn,integral_const]
  simp only [probReal_univ,one_smul]
  linarith

omit hm in
theorem mean_paid {c : M.Policy} (hf : M.FiniteLengths c) (p : Triple) :
    Integrable (M.paidTrial p c) M.law ∧
      (∫ ω, M.paidTrial p c ω ∂M.law) = log 2 * cost p (M.lengths c) := by
  have h (i) (_ : i ∈ Finset.univ) := (hf i).const_mul (p i)
  refine ⟨(integrable_finsetSum _ h).const_mul _,?_⟩
  unfold paidTrial cost lengths
  rw [integral_const_mul,integral_finsetSum _ h]
  simp only [integral_const_mul]

theorem mean_objective {b : ℕ} {c : M.Policy} (hf : M.FiniteLengths c)
    (he : M.MSE b c) (p : Triple) {K : ℝ} (hk : 0 ≤ K) :
    Integrable (M.objective p K c b) M.law ∧
      (∫ ω, M.objective p K c b ω ∂M.law) ≤
        log 2 * cost p (M.lengths c) + K * (2 + ∫ x, ‖x‖ ∂M.μ) := by
  obtain ⟨hp,hp'⟩ := mean_paid hf p
  obtain ⟨hi,hi'⟩ := hm.mean_penalty he
  refine ⟨hp.add (hi.const_mul K),?_⟩
  unfold objective
  rw [integral_add hp (hi.const_mul K),hp',integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi' hk)

end ThreeSensors.Model.Valid

end
