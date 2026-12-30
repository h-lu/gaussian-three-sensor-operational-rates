module

public import Rates.Attainment

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

/-- Coefficients of the four normals in a fixed decreasing order. -/
def combination (p : Triple) (σ : Equiv.Perm Sensor) (s q d t : ℝ) : ℝ :=
  max (p (σ 0) - p (σ 1) - p (σ 2)) 0 * s +
    (p (σ 1) - p (σ 2)) * q +
    min (p (σ 2)) (p (σ 0) - p (σ 1)) * d +
    max (p (σ 1) + p (σ 2) - p (σ 0)) 0 * t

theorem price_comb (m : ℝ) (p : Triple) (σ : Equiv.Perm Sensor) :
    M.price m p σ = combination p σ (M.b100 (σ 0)) (M.b110 (σ 0) (σ 1))
      (M.b211 (σ 0) (σ 1) (σ 2)) (M.b111 m) := rfl

theorem exists_order (p : Triple) : ∃ σ, decreasing p σ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  obtain ⟨j,l,o⟩ := Order3.with_first i
  rcases le_total (p l) (p j) with h|h
  · obtain ⟨σ,rfl,rfl,rfl⟩ := o.perm
    exact ⟨σ,hi _ (Finset.mem_univ _),h⟩
  · obtain ⟨σ,rfl,rfl,rfl⟩ := o.flip.perm
    exact ⟨σ,hi _ (Finset.mem_univ _),h⟩

variable {M} {p : Triple} {σ : Equiv.Perm Sensor}

theorem decreasing.alpha_eq (h : decreasing p σ) :
    alpha p = max (p (σ 1) + p (σ 2) - p (σ 0)) 0 := by
  have o := Order3.of_perm σ
  have hp (i : Sensor) : p i ≤ p (σ 0) := by
    rcases o.cases i with hi|hi|hi
    · rw [hi]
    · rw [hi];exact h.1
    · rw [hi];exact h.2.trans h.1
  have hm : max (p 0) (max (p 1) (p 2)) = p (σ 0) := by
    refine le_antisymm (max_le (hp 0) (max_le (hp 1) (hp 2))) ?_
    rcases Order3.base.cases (σ 0) with hz|hz|hz <;> rw [hz]
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  rw [alpha,hm,o.sum]
  congr 1
  ring

theorem decreasing.cost_eq (_h : decreasing p σ) (a : Triple) :
    cost p a = combination p σ (a (σ 0)) (a (σ 0) + a (σ 1))
      ((∑ i, a i) + a (σ 0)) (∑ i, a i) := by
  have o := Order3.of_perm σ
  rw [cost,o.sum,o.sum,combination]
  rcases le_total (p (σ 1) + p (σ 2)) (p (σ 0)) with he|he
  · rw [max_eq_left (by linarith),min_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith),min_eq_right (by linarith),max_eq_left (by linarith)]
    ring

theorem decreasing.comb_le (h : decreasing p σ) (hp : 0 ≤ p) {a b c d e f g k : ℝ}
    (ha : a ≤ e) (hb : b ≤ f) (hc : c ≤ g) (hd : d ≤ k) :
    combination p σ a b c d ≤ combination p σ e f g k :=
  add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (le_max_right _ _))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.2)))
    (mul_le_mul_of_nonneg_left hc (le_min (hp _) (sub_nonneg.mpr h.1))))
    (mul_le_mul_of_nonneg_left hd (le_max_right _ _))

theorem price_le {a : Triple} {m : ℝ} (ha : a ∈ M.poly m) (hp : 0 ≤ p)
    (h : decreasing p σ) : M.price m p σ ≤ cost p a := by
  obtain ⟨hs,hq,hd,ht⟩ := ha σ
  rw [M.price_comb,h.cost_eq]
  exact h.comb_le hp hs hq hd ht

theorem price_eq_of_tight {a : Triple} {m : ℝ} (h : decreasing p σ)
    (ht : M.Tight m (σ 0) (σ 1) (σ 2)
      (decide (p (σ 1) + p (σ 2) ≤ p (σ 0))) a) : cost p a = M.price m p σ := by
  rw [h.cost_eq,M.price_comb,ht.pair,ht.doubled]
  unfold combination
  by_cases he : p (σ 1) + p (σ 2) ≤ p (σ 0)
  · rw [ht.single (by simp [he]),max_eq_right (by linarith :
      p (σ 1) + p (σ 2) - p (σ 0) ≤ 0),zero_mul,zero_mul]
  · rw [ht.total (by simp [he]),max_eq_right (by linarith :
      p (σ 0) - p (σ 1) - p (σ 2) ≤ 0),zero_mul,zero_mul]

theorem Valid.price_witness (hm : M.Valid) {L : Set Dir} {m : ℝ}
    (ht : M.LineTests L (M.tOf m)) (h : decreasing p σ) :
    ∃ z u, M.Fits L z u ∧ cost p (M.grantRate z u) = M.price m p σ := by
  obtain ⟨z,u,hf,he⟩ := hm.attain_rays ht (Order3.of_perm σ)
    (decide (p (σ 1) + p (σ 2) ≤ p (σ 0)))
  exact ⟨z,u,hf,price_eq_of_tight h he⟩

theorem Valid.min_price (hm : M.Valid) {L : Set Dir} {m : ℝ}
    (ht : M.LineTests L (M.tOf m)) (hp : 0 ≤ p) (h : decreasing p σ) :
    IsLeast (cost p '' M.poly m) (M.price m p σ) := by
  obtain ⟨z,u,hf,he⟩ := hm.price_witness ht h
  refine ⟨⟨_,hf.poly hm ht,he⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact price_le ha hp h

theorem Valid.outer_price (hm : M.Valid) (hp : 0 ≤ p) (h : decreasing p σ) :
    IsLeast (cost p '' M.outer) (M.price M.mOut p σ) := hm.min_price M.outer_tests hp h

theorem Valid.inner_price (hm : M.Valid) (hp : 0 ≤ p) (h : decreasing p σ) :
    IsLeast (cost p '' M.inner) (M.price M.mIn p σ) := hm.min_price M.inner_tests hp h

end ThreeSensors.Model

end
