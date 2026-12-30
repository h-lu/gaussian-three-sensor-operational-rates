module

public import Rates.ProperFaces

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Valid

open MeasureTheory Filter Real ProbabilityTheory FD
open scoped ENNReal Topology
variable {M : Model} (hm : M.Valid)
include hm

variable {q : ℚ} (h : M.Exception q)
include h
theorem strict_price (p : Triple) (hp : 0 ≤ p) (ha : 0 < alpha p) (σ : Equiv.Perm Sensor)
    (ho : decreasing p σ) : ENNReal.ofReal (M.price M.mOut p σ) < M.lowerCost p := by
  rw [ho.alpha_eq] at ha
  have hl : 0 < p (σ 2) := by
    rcases lt_max_iff.mp ha with ht|ht
    · linarith [ho.1]
    linarith
  have hx : ∀ i, 0 < p i := by
    intro i
    rcases (Order3.of_perm σ).cases i with rfl|rfl|rfl
    · exact hl.trans_le (ho.2.trans ho.1)
    · exact hl.trans_le ho.2
    exact hl
  obtain ⟨a,hv,he⟩ := hm.price_positive hx
  have ht := hm.total_strict h hv
  have hs : M.price M.mOut p σ < cost p a := by
    obtain ⟨hs,hq,hd,_⟩ := hm.sequential_outer hv σ
    rw [M.price_comb,ho.cost_eq]
    refine lt_of_le_of_lt (ho.comb_le hp hs hq hd le_rfl) ?_
    exact add_lt_add_right (mul_lt_mul_of_pos_left ht ha) _
  rw [he] at hs
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hm.price_nonneg hp ho) hs)).mpr hs
    |>.trans_eq (ENNReal.ofReal_toReal (hm.lowerCost_lt_top hp).ne)

theorem proper_subsets :
    M.full M.MSE ⊂ M.outer ∧ M.sequential M.MSE ⊂ M.outer ∧
    M.full M.AlmostSure ⊂ M.outer ∧ M.sequential M.AlmostSure ⊂ M.outer := by
  let := hm.prob
  have ho : decreasing 1 1 := ⟨le_rfl,le_rfl⟩
  obtain ⟨a,ha,he⟩ := (hm.outer_price (p:=1) zero_le_one ho).1
  have ht : (∑ i, a i) = M.b111 M.mOut := by
    simpa [price] using he
  have hi (P : Set Triple) (hl : P ⊆ M.sequential M.MSE) : P ⊂ M.outer :=
    ⟨hl.trans hm.sequential_outer,fun hs => (hm.total_strict h (hl (hs ha))).ne ht.symm⟩
  exact ⟨hi _ (M.full_subset_sequential _),hi _ Set.Subset.rfl,
    hi _ (M.full_ae_subset_mse.trans (M.full_subset_sequential _)),hi _ M.sequential_ae_subset_mse⟩

end ThreeSensors.Model.Valid

end
