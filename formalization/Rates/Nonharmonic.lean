module

public import Rates.ScalarCode

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


open MeasureTheory Filter
variable {M : Model} {a : Triple} {q : ℚ} {r : ℕ}

theorem uniform_of_integer (ha : 0 ≤ a) {H K : ℝ}
    (hu : ∀ b : ℕ, ∃ L : M.Codes, M.Budget L (linearBudget a b H) ∧
      ∀ x y, M.report L x = M.report L y → (2:ℝ)^b * ‖M.F x - M.F y‖ ≤ K) :
    M.BoundedOverhead a := by
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ)<2)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i => a i * (1 + (g:ℝ)) + H)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [eventually_ge_atTop 0] with b h
  obtain ⟨L,hL,he⟩ := hu (⌈b⌉₊+g)
  refine ⟨M.policy L,hL.1,uniform_policy fun x y hxy => scaled_error hg.le le_rfl ?_,
    fun i => (hL.2 i).trans ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact he x y hxy
  have hi : a i * (1 + (g:ℝ)) + H ≤ max C 0 :=
    (hC (Set.mem_range_self i)).trans (le_max_left _ _)
  have h₁ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one h).le (show 0 ≤ a i from ha i)
  unfold linearBudget
  push_cast
  linarith

theorem CycleFactor.improve (C : M.CycleFactor q r) (k : Fin r)
    (hm : M.Valid) (h : M.Exception q) (D : Radix.Design q) :
    M.beatsTotal q M.AlmostSure := by
  obtain ⟨a,ha,ht,hf⟩ := (C.residual_valid k hm).flex_total (C.real_only k h)
  obtain ⟨H,_,hc⟩ := hf 1 1 zero_lt_one
  obtain ⟨J,hj⟩ := C.scalar_code k h hm D
  obtain ⟨T,hT,hr⟩ := upper_linear (C.restore k)
  obtain ⟨S,hS,hs⟩ := upper_linear (C.axis k)
  have hn := add_nonneg ha D.nonnegative
  refine ⟨a + D.rate,M.full_uniform_subset_ae ((uniform_of_integer hn (H:=H+J)
    (K:=T*1 + S*(|(q.num:ℝ)| * 4)) ?_).full hn),?_⟩
  · intro b
    obtain ⟨L,hL,hL'⟩ := hc b (C.residual k).unchanged
    obtain ⟨U,hU,hU'⟩ := hj b
    have hL₀ : M.Budget L (linearBudget a b H) := hL
    refine ⟨M.joins L U,(hL₀.join hU).mono ?_,fun x y hxy => ?_⟩
    · intro i
      simp only [linearBudget,Pi.add_apply]
      exact le_of_eq (by ring)
    obtain ⟨h₁,h₂⟩ := report_join.mp hxy
    have hr' : (2:ℝ)^b * ‖C.erase k (M.F x - M.F y)‖ ≤ 1 := by
      rw [map_sub]
      exact hL'.id h₁
    let v := M.F x - M.F y
    have hn' : ‖v‖ ≤ T*‖C.erase k v‖ + S*‖C.component k v‖ :=
      (congrArg norm (C.recover k v)).symm.le.trans (norm_add_le_of_le (hr _) (hs _))
    refine (mul_le_mul_of_nonneg_left hn' (by positivity : (0:ℝ)≤2^b)).trans ?_
    rw [mul_add,mul_left_comm _ T,mul_left_comm _ S]
    exact add_le_add (mul_le_mul_of_nonneg_left hr' hT.le)
      (mul_le_mul_of_nonneg_left (hU' x y h₂) hS.le)
  simp only [Pi.add_apply,Finset.sum_add_distrib,ht]
  linarith [C.rest_total k h,D.total]

theorem Valid.nonharmonic (hm : M.Valid) (h : M.Exception q) (hn : ¬ harmonic q) :
    M.beatsTotal q M.AlmostSure := by
  obtain ⟨C⟩ := factor_exists h.one_le_split
  obtain ⟨D⟩ := Radix.design_exists h.1 h.2.1 hn
  exact C.improve 0 hm h D

theorem Exception.not_equal (h : M.Exception q) (hb : M.beatsTotal q M.AlmostSure) :
    M.full M.AlmostSure ≠ M.inner := by
  obtain ⟨a,ha,he⟩ := hb
  intro hh
  rw [hh] at ha
  have ht : M.b111 M.mIn ≤ ∑ i, a i := (ha 1).2.2.2
  rw [b111,h.inner_eq,h.mu] at ht
  exact he.not_ge ht

end ThreeSensors.Model

end
