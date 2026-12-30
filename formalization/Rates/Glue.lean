module

public import Rates.LargeWord

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {I J : Type}
theorem glue {S : Finset I} (f : I → J) (T : Finset J) (P : Finset I → Prop)
    {a : ℝ} {b : J → ℝ} (ha : 0 ≤ a)
    (h : ∀ j, ∃ D ⊆ part S f j, qty D * a ≤ b j ∧
      ∀ L ⊆ part S f j, (∀ p ∈ L, p ∉ D) → P L) :
    ∃ D ⊆ S, qty D * a ≤ ∑ j ∈ T, b j ∧
      ∀ j ∈ T, ∀ L ⊆ part S f j, (∀ p ∈ L, p ∉ D) → P L := by
  choose E he hb hp using h
  refine ⟨T.biUnion E,?_,?_,?_⟩
  · intro p h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    exact (mem_part.mp (he j hj)).1
  · apply (mul_le_mul_of_nonneg_right qty_union_le ha).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hb j
  intro j hj L hl hn
  exact hp j L hl (fun p hh he => hn p hh (Finset.mem_biUnion.mpr ⟨j,hj,he⟩))

theorem charge {S : Finset I} {D : Finset I} {g : I → ℝ} (hd : D ⊆ S)
    (hg : ∀ x ∈ S, 0 ≤ g x) (h : ∀ x ∈ D, 1 ≤ g x) :
    qty D ≤ ∑ x ∈ S, g x := by simpa using qty_markov hg hd h

theorem total_test {X Y Z : Type} [Fintype Z] [Nonempty Z]
    {m d k : ℕ} (P : Board X Y Z m d k) (C : Finset (X × Y)) :
    (∑ p ∈ C, P.test p) * qty (Finset.univ : Finset Z) =
      ∑ t ∈ C ×ˢ (Finset.univ : Finset Z), P.loss t := by
  rw [Finset.sum_mul,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Board.test,avg,qty,Finset.card_univ]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end ThreeSensors.Cross

end
