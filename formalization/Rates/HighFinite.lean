module

public import Rates.HighSize

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


open MeasureTheory

abbrev GroupAt (r p : ℕ) := Fin r → ZMod p
abbrev Output (r t p q : ℕ) :=
  Reports (GroupAt r p) (ZMod q) (2^short r t) (2^wide r t)

variable {r t p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem Large.fixed_reports (h : Large r t) (ha : 4*2^depth t < p) (hb : p ≤ 8*2^depth t)
    (hq : 2^extra r t < q) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : Ω → Point (GroupAt r p))
    (hv : ∀ f : Point (GroupAt r p) → ℝ, Measurable (fun ω => f (v ω))) :
    ∃ R : Output r t p q, (∫ ω, flag (R.fail (v ω)) ∂μ) ≤ 23 / (2:ℝ)^(2*depth t) := by
  have hp : 128 < p := by
    have ht : 5 ≤ depth t := by unfold depth;have := h.pos;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2) ht)) ha
  have hq' : 2 < q := by
    refine lt_of_le_of_lt ?_ hq
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ extra r t by have := h.hash_pos;omega)
  have hd : 2^(1130*(r*t)) ≤ Fintype.card (ZMod q) := by rw [ZMod.card];exact hq.le
  obtain ⟨hc,hc'⟩ := group_size r ha hb
  obtain ⟨B,hr⟩ := good_books hp hq' hc hd
  have hr' := hr.trans h.small_risk
  obtain ⟨X⟩ := Probe.lists (B.bit_image hr') _ (h.bits_fit hc')
  obtain ⟨Z⟩ := Probe.lists (B.long_image hr') _ (h.long_fit hc')
  obtain ⟨R,hR⟩ := B.fixed X Z μ v hv
  refine ⟨R,hR.trans ?_⟩
  rw [show (23:ℝ)/2^(2*depth t) = 23*(1/2^(2*depth t)) by ring]
  linarith only [hr,h.tail_le]

def bitWidth (r t : ℕ) := 63541*(r*t)+3*r+2
def longWidth (r t : ℕ) := 7091*(r*t)+3*r+1
theorem bit_card (hq : q ≤ 2^(extra r t+1)) :
    Fintype.card (Fin (2^short r t+1) × ZMod q) ≤ 2^bitWidth r t := by
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
  have he : bitWidth r t = short r t + 1 + (extra r t + 1) := by
    unfold bitWidth short extra;ring
  rw [he,pow_add]
  refine Nat.mul_le_mul ?_ hq
  rw [pow_succ]
  have : 0 < (2:ℕ)^short r t := by positivity
  omega

theorem long_card (r t : ℕ) :
    Fintype.card (Fin (2^wide r t+1)) ≤ 2^longWidth r t := by
  rw [Fintype.card_fin,show longWidth r t = wide r t + 1 by rfl,pow_succ]
  have : 0 < (2:ℕ)^wide r t := by positivity
  omega

end ThreeSensors.Projection

end
