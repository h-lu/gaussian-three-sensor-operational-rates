module

public import Rates.Board

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)

variable [Fintype Z] [Nonempty Z]

def test (p : X × Y) := avg (fun z => P.loss (p,z))
omit [Nonempty Z] in
theorem test_nn (p) : 0 ≤ P.test p := avg_nonneg (fun _ => P.loss_nn _)

theorem compare {x x' : X} {y y' : Y} (hf : P.F x = P.F x') (hg : P.G y = P.G y')
    (hs : P.a x + P.b y = P.a x' + P.b y') :
    ‖P.u x + P.v y - (P.u x' + P.v y')‖^2 ≤ 2 * (P.test (x,y) + P.test (x',y')) := by
  have h (z : Z) : ‖P.u x + P.v y - (P.u x' + P.v y')‖^2 ≤
      2 * (P.loss ((x,y),z) + P.loss ((x',y'),z)) := by
    have he : P.words ((x,y),z) = P.words ((x',y'),z) := by simp only [words,sides,entry,hf,hg,hs]
    simpa only [output,add_sub_add_right_eq_sub] using P.common_error he
  simpa only [avg_const,avg_mul,avg_add,test] using avg_mono h

theorem edge {x x' : X} {y y' : Y} (hf : P.F x = P.F x') (hg : P.G y = P.G y')
    (hs : P.a x - P.a x' = P.b y - P.b y') {S : ℝ} (hS : 0 ≤ S)
    (h : 2*S ≤ ‖(P.u x - P.u x') - (P.v y - P.v y')‖) :
    S^2 ≤ P.test (x,y') ∨ S^2 ≤ P.test (x',y) := by
  have ht := P.compare hf hg.symm (by rw [add_comm (P.a x')];exact sub_eq_sub_iff_add_eq_add.mp hs)
  rw [show P.u x + P.v y' - (P.u x' + P.v y) =
    (P.u x - P.u x') - (P.v y - P.v y') by abel] at ht
  by_contra! hn
  nlinarith [hn.1,hn.2]

theorem cross_edge {p t : Point X Y Z} {S : ℝ} (hs : 1 ≤ S)
    (he : P.label p = P.label t) (h : S ≤ ‖P.a p.1.1 - P.a t.1.1‖) :
    S^2 ≤ P.test (p.1.1,t.1.2) ∨ S^2 ≤ P.test (t.1.1,p.1.2) := by
  have hw : P.words p = P.words t := congrArg Prod.fst he
  have hd : P.diff p.1 = P.diff t.1 := congrArg Prod.fst (congrArg Prod.snd he)
  apply P.edge (congrArg Prod.fst (congrArg Prod.fst hw)) (congrArg Prod.snd (congrArg Prod.fst hw))
    _ (by linarith)
  · exact le_trans (by linarith) (P.far hs he h)
  unfold diff at hd
  linear_combination (norm := abel) hd

def row (B : Finset Y) (x : X) := ∑ y ∈ B, P.test (x,y)
def col (A : Finset X) (y : Y) := ∑ x ∈ A, P.test (x,y)

theorem row_inj {B : Finset Y} (hb : B.Nonempty) {x x' : X}
    (hx : P.row B x ≤ qty B) (hx' : P.row B x' ≤ qty B)
    (hf : P.F x = P.F x') (ha : P.a x = P.a x') : x = x' := by
  by_contra hne
  have h (y : Y) : (4:ℝ) ≤ P.test (x,y) + P.test (x',y) := by
    have ht := P.compare hf (y:=y) rfl (by rw [ha])
    rw [add_sub_add_right_eq_sub] at ht
    nlinarith [P.first _ _ ha hne]
  have hh := Finset.sum_le_sum (s:=B) fun y _ => h y
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at hh
  change qty B * 4 ≤ P.row B x + P.row B x' at hh
  linarith [qty_pos.mpr hb]

theorem col_inj {A : Finset X} (ha : A.Nonempty) {y y' : Y}
    (hy : P.col A y ≤ qty A) (hy' : P.col A y' ≤ qty A)
    (hg : P.G y = P.G y') (hb : P.b y = P.b y') : y = y' := by
  by_contra hne
  have h (x : X) : (4:ℝ) ≤ P.test (x,y) + P.test (x,y') := by
    have ht := P.compare (x:=x) rfl hg (by rw [hb])
    rw [add_sub_add_left_eq_sub] at ht
    nlinarith [P.second _ _ hb hne]
  have hh := Finset.sum_le_sum (s:=A) fun x _ => h x
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at hh
  change qty A * 4 ≤ P.col A y + P.col A y' at hh
  linarith [qty_pos.mpr ha]

omit [Fintype Z] [Nonempty Z] in
theorem third_inj {p t : Point X Y Z} (he : P.label p = P.label t) (hp : p.1 = t.1) :
    p = t := by
  refine Prod.ext hp ?_
  by_contra hn
  have h := round_close (x:=P.output p) (y:=P.output t)
    (congrArg Prod.snd (congrArg Prod.snd he))
  rw [output,output,hp,add_sub_add_left_eq_sub] at h
  linarith [P.third _ _ hn]

def rows (A : Finset X) (B : Finset Y) := A.filter (fun x => P.row B x ≤ qty B)
def cols (A : Finset X) (B : Finset Y) := B.filter (fun y => P.col A y ≤ qty A)
def rect (A : Finset X) (B : Finset Y) := P.rows A B ×ˢ P.cols A B

variable {A : Finset X} {B : Finset Y}
omit [Nonempty Z] in
theorem mem_rows {x : X} : x ∈ P.rows A B ↔ x ∈ A ∧ P.row B x ≤ qty B := Finset.mem_filter
omit [Nonempty Z] in
theorem mem_cols {y : Y} : y ∈ P.cols A B ↔ y ∈ B ∧ P.col A y ≤ qty A := Finset.mem_filter

omit [Nonempty Z] in
theorem rect_le (A : Finset X) (B : Finset Y) : P.rect A B ⊆ A ×ˢ B :=
  Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem unique {p t : Point X Y Z} (hp : p.1 ∈ P.rect A B) (ht : t.1 ∈ P.rect A B)
    (he : P.label p = P.label t) (ha : P.a p.1.1 = P.a t.1.1) : p = t := by
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_product.mp ht
  rw [P.mem_rows] at hp₁ ht₁
  rw [P.mem_cols] at hp₂ ht₂
  have hs : P.sides p.1 = P.sides t.1 := congrArg Prod.fst (congrArg Prod.fst he)
  have hd : P.diff p.1 = P.diff t.1 := congrArg Prod.fst (congrArg Prod.snd he)
  rw [diff,diff,ha,sub_right_inj] at hd
  exact P.third_inj he (Prod.ext (P.row_inj ⟨_,hp₂.1⟩ hp₁.2 ht₁.2 (congrArg Prod.fst hs) ha)
    (P.col_inj ⟨_,hp₁.1⟩ hp₂.2 ht₂.2 (congrArg Prod.snd hs) hd))

omit [Nonempty Z] in
theorem drop_rect (A : Finset X) (B : Finset Y) :
    qty (A ×ˢ B) - qty (P.rect A B) ≤ 2 * ∑ p ∈ A ×ˢ B, P.test p := by
  have hx : qty (A \ P.rows A B) * qty B ≤ ∑ p ∈ A ×ˢ B, P.test p := by
    rw [Finset.sum_product]
    refine qty_markov (g:=P.row B) (fun _ _ => Finset.sum_nonneg fun _ _ => P.test_nn _)
      Finset.sdiff_subset ?_
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
    exact le_of_not_ge fun h => h₂ ((P.mem_rows).mpr ⟨h₁,h⟩)
  have hy : qty (B \ P.cols A B) * qty A ≤ ∑ p ∈ A ×ˢ B, P.test p := by
    rw [Finset.sum_product,Finset.sum_comm]
    refine qty_markov (g:=P.col A) (fun _ _ => Finset.sum_nonneg fun _ _ => P.test_nn _)
      Finset.sdiff_subset ?_
    intro y hy
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hy
    exact le_of_not_ge fun h => h₂ ((P.mem_cols).mpr ⟨h₁,h⟩)
  have e₁ := qty_compl (show P.rows A B ⊆ A from Finset.filter_subset _ _)
  have e₂ := qty_compl (show P.cols A B ⊆ B from Finset.filter_subset _ _)
  rw [eq_sub_of_add_eq e₁] at hx
  rw [eq_sub_of_add_eq e₂] at hy
  rw [rect,qty_mul,qty_mul]
  nlinarith only [hx,hy,mul_nonneg (sub_nonneg.mpr (qty_le
    (show P.rows A B ⊆ A from Finset.filter_subset _ _))) (sub_nonneg.mpr (qty_le
    (show P.cols A B ⊆ B from Finset.filter_subset _ _)))]


end ThreeSensors.Cross.Board

end
