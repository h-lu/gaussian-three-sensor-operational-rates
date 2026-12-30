module

public import Rates.Glue

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)
variable [Fintype Z] [Nonempty Z] {A : Finset X} {B : Finset Y} {S : ℝ}


variable [Fintype X] [Fintype Y] {ρ R : ℝ}

def sparse (S : ℝ) (U : Finset (X × Y)) : Prop :=
  (∀ p ∈ U, ∀ t ∈ U, p ≠ t → S^2 ≤ P.test (p.1,t.2) ∨ S^2 ≤ P.test (t.1,p.2)) →
    U.card ≤ 15

omit [Nonempty Z] [Fintype X] [Fintype Y] in
theorem part_sides (A : Finset X) (B : Finset Y) (w : Word × Word) :
    part (P.rect A B) P.sides w =
      part (P.rows A B) P.F w.1 ×ˢ part (P.cols A B) P.G w.2 := by
  ext u
  simp [rect,sides,Prod.ext_iff,and_assoc,and_left_comm,and_comm]

omit [Nonempty Z] in
theorem remove_one (r : Range R S ρ) (A : Finset X) (B : Finset Y) (w : Word × Word) :
    let U := part (P.rect A B) P.sides w
    ∃ D ⊆ U, qty D * ρ ≤ 5 * qty U + ρ * ∑ p ∈ U, P.test p ∧
      ∀ L ⊆ U, (∀ p ∈ L, p ∉ D) → (P.big A B R ρ w ∨ P.sparse S L) := by
  let U := part (P.rect A B) P.sides w
  have hq := qty_nn U
  have hp := r.ppos
  have hn : 0 ≤ ∑ p ∈ U, P.test p := Finset.sum_nonneg (fun _ _ => P.test_nn _)
  by_cases hb : P.big A B R ρ w
  · exact ⟨∅,Finset.empty_subset _,by rw [qty_empty,zero_mul];change 0 ≤ 5 * qty U + ρ * ∑ p ∈ U, P.test p;positivity,
      fun _ _ _ => Or.inl hb⟩
  by_cases he : ∑ p ∈ U, P.test p ≤ qty U
  · have ht : qty U ≤ R^6 * ρ^8 := (lt_of_not_ge hb).le
    unfold U at he ht
    rw [P.part_sides,qty_mul] at ht he
    obtain ⟨D,hd,h₁,h₂⟩ := r.remove ht (fun _ _ => P.test_nn _) he
    rw [mul_assoc 5] at h₁
    dsimp only
    rw [P.part_sides,qty_mul]
    exact ⟨D,hd,h₁.trans (le_add_of_nonneg_right (mul_nonneg hp.le
      (Finset.sum_nonneg (fun _ _ => P.test_nn _)))),fun L hL hh => Or.inr (h₂ L hL hh)⟩
  refine ⟨U,Finset.Subset.refl _,?_,?_⟩
  · change qty U * ρ ≤ 5 * qty U + ρ * ∑ p ∈ U, P.test p
    rw [mul_comm (qty U)]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_of_not_ge he) hp.le)
  intro L hl hd
  right
  intro _
  have hz : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => hd p hp (hl hp)
  simp [hz]

omit [Nonempty Z] in
theorem small_remove (r : Range R S ρ) (A : Finset X) (B : Finset Y) :
    ∃ D ⊆ P.rect A B, qty D * ρ ≤ 5 * qty (A ×ˢ B) + ρ * ∑ p ∈ A ×ˢ B, P.test p ∧
      ∀ w, ¬ P.big A B R ρ w → ∀ L ⊆ part (P.rect A B) P.sides w, (∀ p ∈ L, p ∉ D) →
        P.sparse S L := by
  let T := (P.rect A B).image P.sides
  have ht (p) (hp : p ∈ P.rect A B) : P.sides p ∈ T := Finset.mem_image_of_mem _ hp
  obtain ⟨D,hd,hh,h⟩ := glue (S:=P.rect A B) P.sides T
    (fun L => (∃ p ∈ L, P.big A B R ρ (P.sides p)) ∨ P.sparse S L)
    (b:=fun w => 5 * qty (part (P.rect A B) P.sides w) +
      ρ * ∑ p ∈ part (P.rect A B) P.sides w, P.test p) r.ppos.le (by
    intro w
    obtain ⟨D,hd,h₁,h₂⟩ := P.remove_one r A B w
    refine ⟨D,hd,h₁,fun L hL hl => ?_⟩
    by_cases hn : L.Nonempty
    · obtain ⟨p,hp⟩ := hn
      exact (h₂ L hL hl).imp_left (fun hw => ⟨p,hp,by rwa [(mem_part.mp (hL hp)).2]⟩)
    right
    intro _
    simp [Finset.not_nonempty_iff_eq_empty.mp hn])
  refine ⟨D,hd,hh.trans ?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,qty_parts ht,sum_parts P.test ht]
    exact add_le_add (mul_le_mul_of_nonneg_left (qty_le (P.rect_le A B)) (by norm_num))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (P.rect_le A B)
        (fun _ _ _ => P.test_nn _)) r.ppos.le)
  intro w hn L hl he
  by_cases hu : L.Nonempty
  · obtain ⟨p,hp⟩ := hu
    obtain ⟨hp,hp'⟩ := mem_part.mp (hl hp)
    refine (h w (hp' ▸ ht p hp) L hl he).resolve_left ?_
    rintro ⟨t,ht,hb⟩
    exact hn ((mem_part.mp (hl ht)).2 ▸ hb)
  intro _
  simp [Finset.not_nonempty_iff_eq_empty.mp hu]

end ThreeSensors.Cross.Board

end
