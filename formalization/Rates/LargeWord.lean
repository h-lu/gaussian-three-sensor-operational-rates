module

public import Rates.LargeNumeric

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)
variable [Fintype Z] [Nonempty Z] {A : Finset X} {B : Finset Y} {S : ℝ}


variable {n g : ℕ} {T₁ T₂ ρ : ℝ} {U : Finset (Point X Y Z)}

def closePairs (C : Finset (Point X Y Z)) (S : ℝ) :=
  (C ×ˢ C).filter (P.linked S)

theorem count_closePairs (hs : 1 ≤ S) (hn : 0 ≤ T₂)
    (hB : ∀ v, qty (part B P.b v) ≤ T₂) {W : Finset (Entry m Z)}
    (h : ∀ p ∈ U, p.1 ∈ P.rect A B ∧ P.entry p ∈ W) :
    qty (P.closePairs U S) * S^2 ≤ qty W ^ 2 * (4 * qty A * T₂) := by
  have hf (u) (hu : u ∈ P.closePairs U S) : P.entries u ∈ W ×ˢ W := by
    obtain ⟨hp,ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    exact Finset.mem_product.mpr ⟨(h _ hp).2,(h _ ht).2⟩
  have hh (v) (_ : v ∈ W ×ˢ W) : qty (part (P.closePairs U S) P.entries v) * S^2 ≤
      4 * qty A * T₂ := by
    apply P.fixed_entries hs hn hB
    intro u hu
    obtain ⟨h₁,h₂⟩ := mem_part.mp hu
    obtain ⟨ht,hl⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hp,ht⟩ := Finset.mem_product.mp ht
    exact ⟨(h _ hp).1,(h _ ht).1,hl,h₂⟩
  rw [← qty_parts hf,Finset.sum_mul]
  exact (Finset.sum_le_sum hh).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul];simp [qty,sq])

def big (A : Finset X) (B : Finset Y) (R ρ : ℝ) (w : Word × Word) :=
  R^6 * ρ^8 ≤ qty (part (P.rect A B) P.sides w)

theorem large_word (r : Range ((2:ℝ)^n) S ρ) (hdim : m+k ≤ 8)
    (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂)
    (ha : qty A ≤ ((2:ℝ)^n)^m * T₁) (hb : qty B ≤ ((2:ℝ)^n)^m * T₂)
    (hB : ∀ v, qty (part B P.b v) ≤ T₂) {W : Finset (Entry m Z)}
    {z : Coords m} {w : Word}
    (h : ∀ p ∈ U, p.1 ∈ P.rect A B ∧ P.entry p ∈ W ∧ P.J (P.entry p) = w ∧
      P.big A B ((2:ℝ)^n) ρ (P.sides p.1) ∧ P.loss p ≤ 1 ∧
      ‖P.tail (P.diff p.1 - z)‖ ≤ 2^(n+g)) :
    ∃ D ⊆ U, qty D * ρ ≤ (costTag d k g + 1) * qty W * ((2:ℝ)^n)^m * T₁ * T₂ ∧
      ∀ p ∈ U, ∀ t ∈ U, p ∉ D → t ∉ D → P.label p = P.label t →
        ‖P.a p.1.1 - P.a t.1.1‖ ≤ 2*S := by
  let V := U.image fun p => P.sides p.1
  have hu : qty V * (((2:ℝ)^n)^6 * ρ^8) ≤ qty A * qty B := by
    rw [← qty_mul]
    refine le_trans (sum_rate (S:=P.rect A B) P.sides ?_) (qty_le (P.rect_le A B))
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact (h p hp).2.2.2.1
  have hm := P.count_closePairs (A:=A) (U:=U) (W:=W) r.small h₂ hB
    fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩
  have hc := P.tag_count (g:=g) (n:=n) (z:=z) (C:=U) (W:=V)
    (fun p hp => ⟨Finset.mem_image_of_mem _ hp,(h p hp).2.2.2.2⟩)
  obtain ⟨D,hd,hs,he⟩ := cluster U (P.tag z) (fun p t => S ≤ ‖P.a p.1.1 - P.a t.1.1‖)
    (P.closePairs U S) (fun p hp t ht he hs => Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp,ht⟩,P.equal_of_tag he
        ((h p hp).2.2.1.trans (h t ht).2.2.1.symm),hs⟩)
  refine ⟨D,hd,r.estimate hdim (by unfold costTag;positivity) (qty_nn _) (qty_nn _)
    h₁ h₂ (qty_nn _) (qty_nn _) (qty_nn _) ha hb hu hm
    (hs.trans (mul_le_mul_of_nonneg_right hc (qty_nn _))),?_⟩
  intro p hp t ht hp' ht' hl
  obtain ⟨u,_,hu,hv⟩ := he p hp t ht hp' ht' (P.tag_of_equal hl)
  rw [show P.a p.1.1 - P.a t.1.1 = (P.a u.1.1 - P.a t.1.1) - (P.a u.1.1 - P.a p.1.1) by abel,two_mul]
  exact norm_sub_le_of_le (le_of_not_ge hv) (le_of_not_ge hu)

end ThreeSensors.Cross.Board

end
