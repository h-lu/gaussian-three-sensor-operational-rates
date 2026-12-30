module

public import Rates.Fits

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

theorem poly_iff {a : Triple} {m : ℝ} : a ∈ M.poly m ↔
    ∀ i j l, Order3 i j l →
      M.b100 i ≤ a i ∧ M.b110 i j ≤ a i + a j ∧
      M.b211 i j l ≤ (∑ v, a v) + a i ∧ M.b111 m ≤ ∑ v, a v := by
  refine ⟨?_,fun h p => h _ _ _ (Order3.of_perm p)⟩
  intro h i j l o
  obtain ⟨p,rfl,rfl,rfl⟩ := o.perm
  exact h p

theorem poly_mono {a b : Triple} {m : ℝ} (ha : a ∈ M.poly m) (hb : a ≤ b) :
    b ∈ M.poly m := by
  have hs : (∑ i, a i) ≤ ∑ i, b i := Finset.sum_le_sum fun i _ => hb i
  intro p
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha p
  exact ⟨h₁.trans (hb _),h₂.trans (add_le_add (hb _) (hb _)),h₃.trans (add_le_add hs (hb _)),
    h₄.trans hs⟩

theorem sum_grant (z : Block → ℝ) (u : ℝ) :
    ∑ i, M.grantRate z u i = (∑ i, M.n i) - ∑ i, grant z u i := by
  simp only [grantRate,Finset.sum_sub_distrib]

variable {M} {m u : ℝ} {L : Set Dir} {z : Block → ℝ}

theorem Fits.poly (h : M.Fits L z u) (hm : M.Valid) (ht : M.LineTests L (M.tOf m)) :
    M.grantRate z u ∈ M.poly m := by
  rw [M.poly_iff]
  intro i j l o
  rw [M.b100_eq,M.b110_eq o hm,M.b211_eq o hm,M.b111_eq hm,M.sum_grant]
  simp only [grantRate]
  exact ⟨by linarith [h.single ht i],by linarith [h.pair hm o],
    by linarith [h.doubled hm ht o],by linarith [h.total hm ht]⟩

theorem Valid.program_subset_inner (hm : M.Valid) : M.program ⊆ M.inner := by
  intro a ha
  obtain ⟨_,z,u,hz,hD⟩ := mem_program_iff.mp ha
  apply M.poly_mono ((fits_rat_iff.mpr hz).poly hm M.inner_tests)
  intro i
  change M.n i - grant z u i ≤ a i
  have hd : M.n i - a i ≤ grant z u i := hD i
  linarith

open Prefix

/-- Simultaneous tightness in one of the two price cones. -/
structure Tight (M : Model) (m : ℝ) (i j l : Sensor) (heavy : Bool) (a : Triple) : Prop where
  pair : M.b110 i j = a i + a j
  doubled : M.b211 i j l = (∑ v, a v) + a i
  single : heavy = true → M.b100 i = a i
  total : heavy = false → M.b111 m = ∑ v, a v

theorem Valid.attain_rays (hm : M.Valid) (ht : M.LineTests L (M.tOf m))
    {i j l : Sensor} (o : Order3 i j l) (heavy : Bool) :
    ∃ z u, M.Fits L z u ∧ M.Tight m i j l heavy (M.grantRate z u) := by
  obtain ⟨u,hu⟩ := M.choose_star ht i heavy
  have hz : M.br L u ⊥ = 0 := (hu.fixed _ bot_le).trans M.rd_bot
  obtain ⟨z,hs,h₁,h₂,h₃,h₄,h₅,h₆⟩ := Prefix.greedy i j l heavy (M.capacity_good L u hz)
  have ha := hs.tight
  have hf : M.Fits L z u := ⟨hs.nonneg,hu.nonneg,fun J => hs.bound J (Finset.subset_univ _)⟩
  have hC : M.C₀ ≤ M.Hi i := (le_inf (M.C₀_le i) (M.C₀_le j)).trans (M.pair_le_Hi o)
  rw [capacity,M.group_first,hu.fixed _ hC] at h₁
  rw [capacity,M.group_second,hu.fixed _ (M.pair_le_Hi o)] at h₂
  rw [capacity,M.group_third o,hu.fixed _ le_rfl] at h₃
  rw [capacity,M.group_fifth o,M.br_G i (ht.coord i) hu.nonneg] at h₅
  rw [capacity,M.br_full (M.rd_sixth o hm) _ hu.nonneg] at h₆
  rw [capacity,M.br_full (M.rd_all hm) _ hu.nonneg] at ha
  obtain ⟨h₁₀,h₁₁,h₂₁,h111⟩ := Prefix.totals o z
  refine ⟨z,u,hf,?_,?_,?_,?_⟩
  · rw [M.b110_eq o hm]
    unfold grantRate grant qij
    linarith only [h₁₁,h₂,h₆]
  · have hD := hu.doubled
    have h₅' : (∑ a ∈ fifth i j l, z a) + 2*u = min (M.g i + u) (M.w i) := by
      rw [h₅,← min_add_add_right]
      congr 1 <;> ring
    change ∑ a ∈ third i j l, z a = M.qi i at h₃
    rw [M.b211_eq o hm,M.sum_grant,o.sum (grant z u)]
    unfold grantRate grant
    linarith only [h₂₁,h₁,h₃,h₅',ha,hD]
  · intro he
    have hU := hu.single he
    rw [he,capacity,M.group_heavy o,M.br_U i (ht.coord i) hu.nonneg,
      min_eq_left (by linarith)] at h₄
    rw [M.b100_eq]
    unfold grantRate grant
    linarith only [h₁₀,h₄]
  · intro he
    have hU := hu.total he
    rw [he,capacity,M.group_balanced o] at h₄
    rw [M.b111_eq hm,M.sum_grant,o.sum (grant z u)]
    unfold grant
    linarith only [h111,h₄,h₁,ha,hU]

end ThreeSensors.Model

end
