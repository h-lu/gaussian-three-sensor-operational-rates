module

public import Rates.Test

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.MeshTest

open MeasureTheory Filter Real ProbabilityTheory FD Empirical BaseSample Shakes
open scoped Topology ENNReal
variable {M : Model} {q : ℚ} {i j l : Sensor} {o : Order3 i j l} {p : Triple} {a : ℝ}
  (H : M.MeshTest q o p a) (hm : M.Valid) (hp : 0 ≤ p)
include H hm hp

theorem seed_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ A K : ℝ, 0 ≤ K ∧ ∀ (c : M.Policy) (b : ℕ) (s : Seeds),
      Integrable (fun x => M.paidTrial p c (x,s)) M.μ →
      Integrable (fun x => M.sumBits c (x,s)) M.μ →
      Integrable (fun x => M.penalty c b (x,s)) M.μ →
      (1-δ)^2 * (b * log 2 * a - A) ≤ (∫ x, M.paidTrial p c (x,s) ∂M.μ) +
        K * ((∫ x, M.penalty c b (x,s) ∂M.μ) + 1) := by
  let := hm.1
  obtain ⟨K,hK,hprice⟩ := H
  obtain ⟨C,hC,hg⟩ := Empirical.gaussian_sample hm.2.1
  obtain ⟨D,hD,h⟩ := stable_gaussian hm.2.1 hm.2.2.1.norm
  obtain ⟨S,hS⟩ := h δ hδ hδ'
  obtain ⟨k,hk⟩ := tiny M q o (by positivity : 0 < D*δ^2)
  refine ⟨K * (C + gridFee M.X + k),K*3,by positivity,?_⟩
  intro c b s hc hb hf
  obtain ⟨G,hG,ht,hn⟩ := hm.labels_tail c s hb
  obtain ⟨n,hl,hn'⟩ := (hn.and (eventually_ge_atTop (max b k))).exists
  obtain ⟨hbn,hkn⟩ := max_le_iff.mp hn'
  let m := n-k
  have hnm : n = m+k := (Nat.sub_add_cancel hkn).symm
  have hv := mixed_cost o hS hp hK hc hb hf hG ht (hk n m hnm)
  obtain ⟨I,fi,ne,x,hx,hv',hu⟩ := hg hS.meas hS.lower hS.mass hv.finite hv.nonneg n
  let X : Batch M q i j l := {
    I := I, c := c, s := s, x := x, n := n, b := b, hb := hbn, δ := C, hδ := hC
    full := hu, good := G, words := hl, m := m, size := Nat.sub_le _ _ }
  have hh := hprice X
  rw [X.mixed o p K hx] at hh
  have he : X.baseFee = C + gridFee M.X + k := by
    change C + gridFee M.X + ((n:ℝ) - m) = _
    rw [hnm,Nat.cast_add]
    ring
  rw [he] at hh
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh) (by linarith : 0 ≤ 1-δ)
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hv') (by linarith : 0 ≤ 1-δ)
  have h₃ := h₂.trans hv.bound
  rw [sq,mul_assoc (1-δ),mul_assoc K 3]
  exact h₃

end ThreeSensors.Model.MeshTest

end
