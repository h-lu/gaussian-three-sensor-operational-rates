module

public import Rates.Five

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {X Y Z : Type} {S S' : Finset X} {T : Finset Y} {f : X → Y}
def qty (S : Finset X) : ℝ := S.card
theorem qty_nn (S : Finset X) : 0 ≤ qty S := Nat.cast_nonneg _
theorem qty_pos : 0 < qty S ↔ S.Nonempty := Nat.cast_pos.trans Finset.card_pos
theorem qty_le (h : S ⊆ S') : qty S ≤ qty S' :=
  Nat.cast_le.mpr (Finset.card_le_card h)
theorem qty_inj (g : X → Y) (ht : ∀ x ∈ S, g x ∈ T) (hi : Set.InjOn g S) :
    qty S ≤ qty T := Nat.cast_le.mpr (Finset.card_le_card_of_injOn g ht hi)
theorem qty_image_le [DecidableEq Y] (S : Finset X) (f : X → Y) : qty (S.image f) ≤ qty S :=
  Nat.cast_le.mpr Finset.card_image_le
@[simp] theorem qty_empty : qty (∅ : Finset X) = 0 := by simp [qty]
@[simp] theorem qty_mul (S : Finset X) (T : Finset Y) :
    qty (S ×ˢ T) = qty S * qty T := by simp [qty]
theorem qty_both [DecidableEq X] (S S' : Finset X) : qty (S ∪ S') ≤ qty S + qty S' := by
  unfold qty
  exact_mod_cast Finset.card_union_le _ _
theorem qty_union_le [DecidableEq Y] {E : X → Finset Y} : qty (S.biUnion E) ≤ ∑ x ∈ S, qty (E x) := by
  unfold qty
  exact_mod_cast Finset.card_biUnion_le
theorem qty_compl [DecidableEq X] (h : S ⊆ S') : qty (S' \ S) + qty S = qty S' := by
  unfold qty
  exact_mod_cast Finset.card_sdiff_add_card_eq_card h

def part (S : Finset X) (f : X → Y) (y : Y) := S.filter (fun x => f x = y)
@[simp] theorem mem_part {y : Y} {x : X} :
    x ∈ part S f y ↔ x ∈ S ∧ f x = y := Finset.mem_filter
theorem part_le (S : Finset X) (f : X → Y) (y) : part S f y ⊆ S := Finset.filter_subset _ _
theorem sum_parts (g : X → ℝ) (hf : ∀ x ∈ S, f x ∈ T) :
    ∑ y ∈ T, ∑ x ∈ part S f y, g x = ∑ x ∈ S, g x :=
  Finset.sum_fiberwise_of_maps_to hf g

theorem qty_parts (hf : ∀ x ∈ S, f x ∈ T) : ∑ y ∈ T, qty (part S f y) = qty S := by
  simpa only [qty,Finset.sum_const,nsmul_eq_mul,mul_one] using sum_parts (fun _ => 1) hf

theorem count_parts {C : ℝ} (hf : ∀ x ∈ S, f x ∈ T)
    (hb : ∀ y ∈ T, qty (part S f y) ≤ C) : qty S ≤ qty T * C := by
  rw [← qty_parts hf]
  exact (Finset.sum_le_sum hb).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul];rfl)

theorem qty_markov {g : X → ℝ} {c : ℝ} (h : ∀ x ∈ S, 0 ≤ g x)
    (hS : S' ⊆ S) (hl : ∀ x ∈ S', c ≤ g x) : qty S' * c ≤ ∑ x ∈ S, g x :=
  calc
    _ = ∑ _ ∈ S', c := by rw [Finset.sum_const,nsmul_eq_mul];rfl
    _ ≤ ∑ x ∈ S', g x := Finset.sum_le_sum hl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun x hx _ => h _ hx)

theorem qty_Cauchy (S : Finset X) (f : X → ℝ) :
    (∑ x ∈ S, f x)^2 ≤ qty S * (∑ x ∈ S, f x ^ 2) := by
  simpa [qty] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => 1) f

end ThreeSensors.Cross

end
