module

public import Rates.ShiftCount

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)
variable [Fintype Z] [Nonempty Z] {A : Finset X} {B : Finset Y} {S : ℝ}


abbrev Match (X Y Z : Type) := Point X Y Z × Point X Y Z

def entries (p : Match X Y Z) := (P.entry p.1,P.entry p.2)
def xx (p : Match X Y Z) := (p.1.1.1,p.2.1.1)
def yy (p : Match X Y Z) := (p.1.1.2,p.2.1.2)
def linked (S : ℝ) (p : Match X Y Z) :=
  P.label p.1 = P.label p.2 ∧ S ≤ ‖P.a p.1.1.1 - P.a p.2.1.1‖

omit [Nonempty Z] in
theorem linked_active {p : Match X Y Z}
    (hp : p.1.1 ∈ P.rect A B) (ht : p.2.1 ∈ P.rect A B) (hs : 1 ≤ S) (he : P.linked S p)
    {u : Entry m Z × Entry m Z} (hu : P.entries p = u) :
    xx p ∈ P.active A B S ((1/2:ℝ) • (u.1.1 - u.2.1)) := by
  subst u
  have hd : P.diff p.1.1 = P.diff p.2.1 := congrArg Prod.fst (congrArg Prod.snd he.1)
  have hw : P.sides p.1.1 = P.sides p.2.1 := congrArg Prod.fst (congrArg Prod.fst he.1)
  have hg := P.far hs he.1 he.2
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hx',hy'⟩ := Finset.mem_product.mp ht
  refine Finset.mem_filter.mpr ⟨P.left_iff.mpr ⟨hx,hx',congrArg Prod.fst hw,?_⟩,yy p,
    P.right_iff.mpr ⟨hy,hy',congrArg Prod.snd hw,?_⟩,hg⟩
  all_goals
    simp only [entries,entry,xx,yy]
    unfold diff at hd
  · rw [sub_eq_iff_eq_add.mp hd];module
  rw [sub_eq_iff_eq_add.mp hd];module

theorem match_unique {p t : Match X Y Z}
    (hp : p.1.1 ∈ P.rect A B) (hp' : p.2.1 ∈ P.rect A B)
    (ht' : t.2.1 ∈ P.rect A B)
    (he : P.label p.1 = P.label p.2) (hf : P.label t.1 = P.label t.2)
    (hu : P.entries p = P.entries t) (hx : xx p = xx t) (hy : p.1.1.2 = t.1.1.2) : p = t := by
  have hu' : P.entry p.1 = P.entry t.1 := congrArg Prod.fst hu
  have hv' : P.entry p.2 = P.entry t.2 := congrArg Prod.snd hu
  have h₂ := congrArg Prod.fst hv'
  have hx₂ : p.2.1.1 = t.2.1.1 := congrArg Prod.snd hx
  change P.a p.2.1.1 + P.b p.2.1.2 = P.a t.2.1.1 + P.b t.2.1.2 at h₂
  rw [hx₂,add_right_inj] at h₂
  have he' : P.G p.1.1.2 = P.G p.2.1.2 := congrArg Prod.snd (congrArg Prod.fst (congrArg Prod.fst he))
  have hf' : P.G t.1.1.2 = P.G t.2.1.2 := congrArg Prod.snd (congrArg Prod.fst (congrArg Prod.fst hf))
  rw [hy] at he'
  have ha := (Finset.mem_product.mp (P.rect_le _ _ hp)).1
  have h₃ := P.col_inj (show A.Nonempty from ⟨_,ha⟩)
    (P.mem_cols.mp (Finset.mem_product.mp hp').2).2
    (P.mem_cols.mp (Finset.mem_product.mp ht').2).2 (he'.symm.trans hf') h₂
  have h₄ : p.1.1.1 = t.1.1.1 := congrArg (@Prod.fst X X) hx
  have h₅ : p.1.2 = t.1.2 := congrArg (@Prod.snd (Coords m) Z) hu'
  have h₆ : p.2.2 = t.2.2 := congrArg (@Prod.snd (Coords m) Z) hv'
  exact Prod.ext (Prod.ext (Prod.ext h₄ hy) h₅) (Prod.ext (Prod.ext hx₂ h₃) h₆)

theorem fixed_entries (hs : 1 ≤ S) {T : ℝ} (hn : 0 ≤ T)
    (hB : ∀ v, qty (part B P.b v) ≤ T)
    (H : Finset (Match X Y Z)) (u : Entry m Z × Entry m Z)
    (h : ∀ p ∈ H, p.1.1 ∈ P.rect A B ∧ p.2.1 ∈ P.rect A B ∧
      P.linked S p ∧ P.entries p = u) :
    qty H * S^2 ≤ 4 * qty A * T := by
  let z := (1/2:ℝ) • (u.1.1 - u.2.1)
  let D := P.active A B S z
  have hh (p) (hp : p ∈ H) : xx p ∈ D :=
    P.linked_active (h p hp).1 (h p hp).2.1 hs (h p hp).2.2.1 (h p hp).2.2.2
  have hk : qty H ≤ qty D * T := by
    apply count_parts hh
    intro x _
    apply le_trans _ (hB (u.1.1 - P.a x.1))
    refine qty_inj (fun p : Match X Y Z => p.1.1.2) ?_ ?_
    · intro p hp
      obtain ⟨hp,hx⟩ := mem_part.mp hp
      obtain ⟨hr,_,_,hu⟩ := h p hp
      refine mem_part.mpr ⟨(Finset.mem_product.mp (P.rect_le _ _ hr)).2,?_⟩
      rw [← hu,← hx]
      exact (add_sub_cancel_left _ _).symm
    intro p hp t ht hy
    obtain ⟨hp,hx⟩ := mem_part.mp hp
    obtain ⟨ht,hx'⟩ := mem_part.mp ht
    obtain ⟨ha,hb,he,hu⟩ := h p hp
    obtain ⟨_,hc,hf,hv⟩ := h t ht
    exact P.match_unique ha hb hc he.1 hf.1 (hu.trans hv.symm) (hx.trans hx'.symm) hy
  refine (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (P.many_columns _ _ (by linarith) _) hn

end ThreeSensors.Cross.Board

end
