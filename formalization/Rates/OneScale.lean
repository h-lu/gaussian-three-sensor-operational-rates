module

public import Rates.AllLarge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)
variable [Fintype Z] [Nonempty Z] {A : Finset X} {B : Finset Y} {S : ℝ}


variable [Fintype X] [Fintype Y] {ρ : ℝ} {n g : ℕ}

def fee (m d k g : ℕ) := 5 + largeFee m d k g
theorem fee_pos (m d k g : ℕ) : 0 < fee m d k g := by
  unfold fee largeFee costTag
  positivity

def Few (S : ℝ) (L : Finset (Point X Y Z)) : Prop :=
  (∀ p ∈ L, ∀ t ∈ L, P.label p = P.label t) →
  (∀ p ∈ L, ∀ t ∈ L, p ≠ t → 2*S < ‖P.a p.1.1 - P.a t.1.1‖) → L.card ≤ 15

omit [Fintype X] [Fintype Y] in
theorem few_sparse {L : Finset (Point X Y Z)} (hs : 1 ≤ S)
    (hh : P.sparse S (L.image Prod.fst)) : P.Few S L := by
  intro h he
  have inj : Set.InjOn Prod.fst (L : Set (Point X Y Z)) := fun _ hp _ ht hx =>
    P.third_inj (h _ hp _ ht) hx
  rw [← Finset.card_image_of_injOn inj]
  apply hh
  intro x hx y hy hn
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  have hm := he p hp t ht (fun e => hn (congrArg Prod.fst e))
  exact P.cross_edge hs (h _ hp _ ht) (le_trans (by linarith) hm.le)

theorem remove (r : Range ((2:ℝ)^n) S ρ) (hdim : m+k ≤ 8) (C : P.Parent A B n g) :
    ∃ D ⊆ pool A B Z,
      qty D * ρ ≤ fee m d k g * qty (pool A B Z) + 4*ρ*(∑ p ∈ pool A B Z, P.loss p) ∧
      ∀ L ⊆ pool A B Z, (∀ p ∈ L, p ∉ D) → P.Few S L := by
  obtain ⟨D,hd,hd',hs⟩ := P.small_remove r A B
  obtain ⟨E,he,he',hl⟩ := P.large_remove r hdim C
  let U := pool A B Z
  let W := (A ×ˢ B) \ P.rect A B
  let V := U.filter fun p => 1 < P.loss p
  let Z₀ : Finset Z := Finset.univ
  let R := ((W ×ˢ Z₀ ∪ D ×ˢ Z₀) ∪ E) ∪ V
  have hV : V ⊆ U := Finset.filter_subset _ _
  have hD : R ⊆ U := by
    apply Finset.union_subset _ hV
    apply Finset.union_subset _ (he.trans (Finset.filter_subset _ _))
    exact Finset.union_subset (Finset.product_subset_product Finset.sdiff_subset (Finset.Subset.refl _))
      (Finset.product_subset_product (hd.trans (P.rect_le _ _)) (Finset.Subset.refl _))
  refine ⟨R,hD,?_,?_⟩
  · have hW := qty_compl (P.rect_le A B)
    have ht := total_test P (A ×ˢ B)
    change (∑ p ∈ A ×ˢ B, P.test p) * qty Z₀ = ∑ p ∈ U, P.loss p at ht
    have hW' : qty (W ×ˢ Z₀) ≤ 2 * ∑ p ∈ U, P.loss p := by
      rw [qty_mul,← ht,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((eq_sub_of_add_eq hW).le.trans (P.drop_rect A B)) (qty_nn _)
    have hD' : qty (D ×ˢ Z₀) * ρ ≤ 5 * qty U + ρ * ∑ p ∈ U, P.loss p := by
      have heq : qty U = qty (A ×ˢ B) * qty Z₀ := qty_mul _ _
      rw [qty_mul,← ht,heq]
      linarith only [mul_le_mul_of_nonneg_right hd' (qty_nn Z₀)]
    have hV' := charge hV (g:=P.loss) (fun _ _ => P.loss_nn _) (fun _ h => (Finset.mem_filter.mp h).2.le)
    have hq : qty R ≤ qty (W ×ˢ Z₀) + qty (D ×ˢ Z₀) + qty E + qty V :=
      (qty_both _ _).trans (add_le_add ((qty_both _ _).trans (add_le_add (qty_both _ _) le_rfl)) le_rfl)
    change qty R * ρ ≤ (5+largeFee m d k g)*qty U + 4*ρ*∑ p ∈ U, P.loss p
    change qty E * ρ ≤ largeFee m d k g * qty U at he'
    linarith only [he',hD',mul_le_mul_of_nonneg_right hW' r.ppos.le,
      mul_le_mul_of_nonneg_right hq r.ppos.le,mul_le_mul_of_nonneg_right hV' r.ppos.le]
  intro L hL hn hall hsep
  have hg (p) (hp : p ∈ L) : p.1 ∈ P.rect A B ∧ p.1 ∉ D ∧ p ∉ E ∧ P.loss p ≤ 1 := by
    have hh := hn p hp
    have hu := hL hp
    simp only [R,V,W,Z₀,Finset.mem_union,Finset.mem_product,Finset.mem_sdiff,
      Finset.mem_univ,Finset.mem_filter,show p ∈ U from hu,and_true,true_and,not_or,not_lt] at hh
    exact ⟨by by_contra h;exact hh.1.1.1 ⟨Finset.mem_product.mp (Finset.mem_product.mp hu).1,h⟩,hh.1.1.2,hh.1.2,hh.2⟩
  by_cases hne : L.Nonempty
  · obtain ⟨u,hu⟩ := hne
    have hw (p) (hp : p ∈ L) : P.sides p.1 = P.sides u.1 :=
      congrArg Prod.fst (congrArg Prod.fst (hall p hp u hu))
    by_cases hb : P.big A B ((2:ℝ)^n) ρ (P.sides u.1)
    · have hx (p) (hp : p ∈ L) : p ∈ P.accepted A B n ρ := Finset.mem_filter.mpr
        ⟨hL hp,(hg p hp).1,(hw p hp).symm ▸ hb,(hg p hp).2.2.2⟩
      apply le_trans _ (by decide : 1 ≤ 15)
      apply Finset.card_le_one.mpr
      intro p hp t ht
      by_contra hpt
      exact (hsep p hp t ht hpt).not_ge
        (hl _ (hx p hp) _ (hx t ht) (hg _ hp).2.2.1 (hg _ ht).2.2.1 (hall _ hp _ ht))
    refine P.few_sparse r.small (hs _ hb _ ?_ ?_) hall hsep
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact mem_part.mpr ⟨(hg p hp).1,hw p hp⟩
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact (hg p hp).2.1
  simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end ThreeSensors.Cross.Board

end
