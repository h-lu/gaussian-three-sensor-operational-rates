module

public import Rates.Tests

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)
variable [Fintype Z] [Nonempty Z] {A : Finset X} {B : Finset Y} {S : ℝ}


def pairsLeft (A : Finset X) (B : Finset Y) (z : Coords m) :=
  (P.rows A B ×ˢ P.rows A B).filter fun p => P.F p.1 = P.F p.2 ∧ P.a p.1 - P.a p.2 = z
def pairsRight (A : Finset X) (B : Finset Y) (z : Coords m) :=
  (P.cols A B ×ˢ P.cols A B).filter fun p => P.G p.1 = P.G p.2 ∧ P.b p.1 - P.b p.2 = z

omit [Nonempty Z] in
theorem left_iff {z : Coords m} {p} : p ∈ P.pairsLeft A B z ↔
    p.1 ∈ P.rows A B ∧ p.2 ∈ P.rows A B ∧ P.F p.1 = P.F p.2 ∧ P.a p.1 - P.a p.2 = z := by
  simp [pairsLeft,and_assoc]
omit [Nonempty Z] in
theorem right_iff {z : Coords m} {p} : p ∈ P.pairsRight A B z ↔
    p.1 ∈ P.cols A B ∧ p.2 ∈ P.cols A B ∧ P.G p.1 = P.G p.2 ∧ P.b p.1 - P.b p.2 = z := by
  simp [pairsRight,and_assoc]

variable {z : Coords m}
theorem left_entries (hb : B.Nonempty) :
    Set.InjOn (@Prod.fst X X) (P.pairsLeft A B z) ∧ Set.InjOn (@Prod.snd X X) (P.pairsLeft A B z) := by
  constructor
  · rintro ⟨a,b⟩ hp ⟨a',b'⟩ ht he
    change a = a' at he
    subst a'
    obtain ⟨_,hb₁,hf,ha⟩ := P.left_iff.mp hp
    obtain ⟨_,hb₂,hg,hc⟩ := P.left_iff.mp ht
    exact Prod.ext rfl (P.row_inj hb (P.mem_rows.mp hb₁).2 (P.mem_rows.mp hb₂).2
      (hf.symm.trans hg) (sub_right_inj.mp (ha.trans hc.symm)))
  rintro ⟨a,b⟩ hp ⟨a',b'⟩ ht he
  change b = b' at he
  subst b'
  obtain ⟨ha₁,_,hf,ha⟩ := P.left_iff.mp hp
  obtain ⟨ha₂,_,hg,hc⟩ := P.left_iff.mp ht
  exact Prod.ext (P.row_inj hb (P.mem_rows.mp ha₁).2 (P.mem_rows.mp ha₂).2
    (hf.trans hg.symm) (sub_left_inj.mp (ha.trans hc.symm))) rfl

def apart (S : ℝ) (p : X × X) (t : Y × Y) :=
  2*S ≤ ‖(P.u p.1 - P.u p.2) - (P.v t.1 - P.v t.2)‖

theorem fixed_column (hs : 0 < S) {t} (ht : t ∈ P.pairsRight A B z) :
    qty ((P.pairsLeft A B z).filter fun p => P.apart S p t) * S^2 ≤ 2 * qty A := by
  obtain ⟨h₁,h₂,hg,hh⟩ := P.right_iff.mp ht
  obtain ⟨hb,hc⟩ := P.mem_cols.mp h₁
  obtain ⟨_,hc'⟩ := P.mem_cols.mp h₂
  have hi := P.left_entries (z:=z) (A:=A) (show B.Nonempty from ⟨_,hb⟩)
  let U := P.pairsLeft A B z
  let E := U.filter fun p => P.apart S p t
  let W := fun p : X × X => S^2 ≤ P.test (p.1,t.2)
  have hl : qty (E.filter W) ≤ qty (A.filter (fun x => S^2 ≤ P.test (x,t.2))) := by
    refine qty_inj Prod.fst ?_ (hi.1.mono (fun _ hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1))
    intro p hp
    obtain ⟨he,hw⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(P.mem_rows.mp (P.left_iff.mp (Finset.mem_filter.mp he).1).1).1,hw⟩
  have hr : qty (E.filter (fun p => ¬ W p)) ≤ qty (A.filter (fun x => S^2 ≤ P.test (x,t.1))) := by
    refine qty_inj Prod.snd ?_ (hi.2.mono (fun _ hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1))
    intro p hp
    obtain ⟨he,hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,hd⟩ := Finset.mem_filter.mp he
    obtain ⟨_,hp',hf,hx⟩ := P.left_iff.mp hu
    exact Finset.mem_filter.mpr ⟨(P.mem_rows.mp hp').1,
      (P.edge hf hg (hx.trans hh.symm) hs.le hd).resolve_left hw⟩
  have hm (y) : qty (A.filter (fun x => S^2 ≤ P.test (x,y))) * S^2 ≤ P.col A y :=
    qty_markov (fun _ _ => P.test_nn _) (Finset.filter_subset _ _) fun _ h => (Finset.mem_filter.mp h).2
  have he : qty (E.filter W) + qty (E.filter (fun p => ¬ W p)) = qty E := by
    unfold qty
    exact_mod_cast Finset.card_filter_add_card_filter_not W
  change qty E * S^2 ≤ _
  rw [← he,add_mul,two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans ((hm _).trans hc'))
    ((mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans ((hm _).trans hc))

def active (A : Finset X) (B : Finset Y) (S : ℝ) (z : Coords m) :=
  (P.pairsLeft A B z).filter fun p => ∃ t ∈ P.pairsRight A B z,
    16*S ≤ ‖(P.u p.1 - P.u p.2) - (P.v t.1 - P.v t.2)‖

theorem many_columns (A : Finset X) (B : Finset Y) (hs : 0 < S) (z : Coords m) :
    qty (P.active A B S z) * S^2 ≤ 4 * qty A := by
  let V (t : Y × Y) := P.v t.1 - P.v t.2
  let U (p : X × X) := P.u p.1 - P.u p.2
  let E t := (P.pairsLeft A B z).filter fun p => P.apart S p t
  have ha := qty_nn A
  by_cases hn : (P.pairsRight A B z).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨w,hw,hr⟩ := Finset.exists_max_image (P.pairsRight A B z) (fun w => ‖V w - V t‖) ⟨t,ht⟩
    have hh : P.active A B S z ⊆ E t ∪ E w := by
      intro p hp
      obtain ⟨hp',v,hv,hd⟩ := Finset.mem_filter.mp hp
      have hf (x y z : Coords d) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
        rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
        exact dist_triangle _ _ _
      have h₁ := hf (U p) (V t) (V v)
      rw [norm_sub_rev (V t)] at h₁
      have h₂ := hf (V w) (U p) (V t)
      rw [norm_sub_rev (V w) (U p)] at h₂
      change 16*S ≤ ‖U p - V v‖ at hd
      by_cases h : 2*S ≤ ‖U p - V t‖
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp',h⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hp',show 2*S ≤ ‖U p - V w‖ by linarith only [h₁,h₂,h,hd,hs,hr v hv]⟩)
    have hu := (qty_le hh).trans (qty_both (E t) (E w))
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
    rw [add_mul]
    exact (add_le_add (P.fixed_column hs ht) (P.fixed_column hs hw)).trans_eq (by ring)
  have he : P.active A B S z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    let ⟨t,ht,_⟩ := (Finset.mem_filter.mp hp).2
    hn ⟨t,ht⟩
  rw [he,qty_empty,zero_mul]
  positivity


end ThreeSensors.Cross.Board

end
