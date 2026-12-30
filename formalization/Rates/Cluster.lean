module

public import Rates.MatchCount

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {I J : Type}

theorem clean (S : Finset I) (E : I → I → Prop) :
    ∃ D ⊆ S, qty D ^ 2 ≤ qty ((S ×ˢ S).filter fun p => E p.1 p.2) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∉ D → y ∉ D → ∃ z ∈ S, ¬ E z x ∧ ¬ E z y := by
  by_cases hn : S.Nonempty
  · let A (x : I) := S.filter (E x)
    obtain ⟨z,hz,hm⟩ := Finset.exists_min_image S (fun x => qty (A x)) hn
    refine ⟨A z,Finset.filter_subset _ _,?_,fun x hx y hy hx' hy' => ⟨z,hz,
      fun h => hx' (Finset.mem_filter.mpr ⟨hx,h⟩),fun h => hy' (Finset.mem_filter.mpr ⟨hy,h⟩)⟩⟩
    have hh := Finset.sum_le_sum hm
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    refine le_trans ((sq (qty (A z))).le.trans
      (mul_le_mul_of_nonneg_right (qty_le (show A z ⊆ S from Finset.filter_subset _ _)) (qty_nn _)))
      (hh.trans_eq ?_)
    have he : ∀ T : Finset (I × I), qty T = ∑ _ ∈ T, (1:ℝ) := by simp [qty]
    rw [he,Finset.sum_filter,Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => by simp [A,qty]
  rw [Finset.not_nonempty_iff_eq_empty.mp hn]
  exact ⟨∅,by simp⟩

theorem cluster [DecidableEq J] (S : Finset I) (f : I → J) (E : I → I → Prop)
    (H : Finset (I × I))
    (hh : ∀ x ∈ S, ∀ y ∈ S, f x = f y → E x y → (x,y) ∈ H) :
    ∃ D ⊆ S, qty D ^ 2 ≤ qty (S.image f) * qty H ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∉ D → y ∉ D → f x = f y →
        ∃ z ∈ S, ¬ E z x ∧ ¬ E z y := by
  let L := S.image f
  choose A ha hs hc using fun j => clean (part S f j) E
  let D := L.biUnion A
  have hi x (hx : x ∈ S) : f x ∈ L := Finset.mem_image_of_mem _ hx
  refine ⟨D,?_,?_,?_⟩
  · intro i h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    exact part_le _ _ _ (ha j hj)
  · let B (j : J) := ((part S f j ×ˢ part S f j).filter fun p => E p.1 p.2)
    have hd : (L : Set J).PairwiseDisjoint B := by
      intro i _ j _ h
      refine Finset.disjoint_left.mpr fun p hp hp' => h ?_
      exact (mem_part.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2.symm.trans
        (mem_part.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1).2
    have hb : L.biUnion B ⊆ H := by
      intro p hp
      obtain ⟨j,_,hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hu
      obtain ⟨hx,hx'⟩ := mem_part.mp hx
      obtain ⟨hy,hy'⟩ := mem_part.mp hy
      exact hh _ hx _ hy (hx'.trans hy'.symm) he
    have hu : ∑ j ∈ L, qty (B j) ≤ qty H := by
      simpa only [qty,Finset.card_biUnion hd,Nat.cast_sum] using qty_le hb
    have hD : qty D ≤ ∑ j ∈ L, qty (A j) := qty_union_le
    refine (pow_le_pow_left₀ (qty_nn D) hD 2).trans ((qty_Cauchy L _).trans
      (mul_le_mul_of_nonneg_left ?_ (qty_nn _)))
    exact (Finset.sum_le_sum fun j (_ : j ∈ L) => hs j).trans hu
  intro x hx y hy hx' hy' he
  have hj := hi _ hx
  obtain ⟨z,hz,ha,hb⟩ := hc (f x) x (mem_part.mpr ⟨hx,rfl⟩) y
    (mem_part.mpr ⟨hy,he.symm⟩) (fun h => hx' (Finset.mem_biUnion.mpr ⟨_,hj,h⟩))
    (fun h => hy' (Finset.mem_biUnion.mpr ⟨_,hj,h⟩))
  exact ⟨z,(mem_part.mp hz).1,ha,hb⟩

end ThreeSensors.Cross

end
