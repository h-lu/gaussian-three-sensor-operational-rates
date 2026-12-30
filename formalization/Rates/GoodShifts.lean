module

public import Rates.Stable

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Empirical


open MeasureTheory Filter Real FD
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {S : Set V} {r d : ℝ}

omit [BorelSpace V] in
theorem Stable.shift_ae (h : Stable μ S r d) {e : V → ℝ} {a : ℝ}
    (hm : Measurable e) (he : ∀ᵐ x ∂μ, e x ≤ a) {z : V} (hz : ‖z‖ ≤ d) :
    ∀ᵐ x ∂μ, x ∈ S → e (x+z) ≤ a := by
  let g : V → ℝ := fun x => max (e x - a) 0
  have hg : g =ᵐ[μ] 0 := he.mono fun x hx => max_eq_right (sub_nonpos.mpr hx)
  have hi : Integrable g μ := (integrable_zero _ _ _).congr hg.symm
  have hn (x) : 0 ≤ g x := le_max_right _ _
  obtain ⟨hf,hb⟩ := h.move z hz g (by unfold g;fun_prop) hn hi
  rw [integral_congr_ae hg,show (∫ x : V, (0 : V → ℝ) x ∂μ) = 0 from integral_zero _ _] at hb
  have hp : 0 < r := lt_of_lt_of_le (by norm_num) h.lower
  have ht : 0 ≤ S.indicator (fun y => g (y+z)) := fun x =>
    Set.indicator_nonneg (fun _ _ => hn _) _
  have hz' := (integral_eq_zero_iff_of_nonneg ht hf).mp
    (le_antisymm (nonpos_of_mul_nonpos_right hb hp) (integral_nonneg ht))
  filter_upwards [hz'] with x hx
  intro hS
  rw [Set.indicator_of_mem hS] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (show g (x+z) = 0 from hx).le)

theorem Stable.restrict_shifts (h : Stable μ S r d) {e : V → ℝ} {a : ℝ} {J : Type}
    [Finite J] {z : J → V} (hz : ∀ j, ‖z j‖ ≤ d) (hm : Measurable e)
    (he : ∀ᵐ x ∂μ, e x ≤ a) :
    ∃ U ⊆ S, MeasurableSet U ∧ r < μ.real U ∧ ∀ x ∈ U, ∀ j, e (x+z j) ≤ a := by
  let U := S ∩ ⋂ j, {x | e (x+z j) ≤ a}
  have hu : MeasurableSet U := h.meas.inter (MeasurableSet.iInter fun j =>
    measurableSet_le (hm.comp (measurable_id.add_const _)) measurable_const)
  refine ⟨U,Set.inter_subset_left,hu,?_,fun x hx => Set.mem_iInter.mp hx.2⟩
  have h' := ae_all_iff.mpr (fun j => h.shift_ae hm he (hz j))
  have ht : S =ᵐ[μ] U := by
    filter_upwards [h'] with x hx
    exact ⟨fun hx' => ⟨hx',Set.mem_iInter.mpr fun j => hx j hx'⟩,fun h => h.1⟩
  rw [← measureReal_congr ht]
  exact h.mass

end ThreeSensors.Empirical

end
