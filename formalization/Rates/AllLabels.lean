module

public import Rates.Resolution

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)

variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]

omit [Fintype X] [Fintype Y] in
theorem inside_test (h : ∀ p, P.loss p ≤ 1) (p : X × Y) : P.test p ≤ 1 :=
  avg_le fun _ => h _

theorem all_pass (h : ∀ p, P.loss p ≤ 1) (p : X × Y) :
    p ∈ P.rect Finset.univ Finset.univ := by
  apply Finset.mem_product.mpr
  constructor
  · refine P.mem_rows.mpr ⟨Finset.mem_univ _,?_⟩
    exact (Finset.sum_le_sum (s:=Finset.univ) fun y _ => P.inside_test h (p.1,y)).trans_eq
      (by simp [qty])
  refine P.mem_cols.mpr ⟨Finset.mem_univ _,?_⟩
  exact (Finset.sum_le_sum (s:=Finset.univ) fun x _ => P.inside_test h (x,p.2)).trans_eq
    (by simp [qty])

omit [Fintype X] [Fintype Y] in
theorem same_a {p t : Point X Y Z} (he : P.label p = P.label t) (h : ∀ p, P.loss p ≤ 1) :
    P.a p.1.1 = P.a t.1.1 := by
  by_contra hn
  have hx := ((P.intA p.1.1).sub (P.intA t.1.1)).one (sub_ne_zero.mpr hn)
  have hf := P.far (S:=1) le_rfl he hx
  have hw : P.words p = P.words t := congrArg Prod.fst he
  have hd : P.diff p.1 = P.diff t.1 := congrArg Prod.fst (congrArg Prod.snd he)
  have h₁ : P.F p.1.1 = P.F t.1.1 := congrArg Prod.fst (congrArg Prod.fst hw)
  have h₂ : P.G p.1.2 = P.G t.1.2 := congrArg Prod.snd (congrArg Prod.fst hw)
  have h₃ : P.a p.1.1 - P.a t.1.1 = P.b p.1.2 - P.b t.1.2 := by
    unfold diff at hd
    linear_combination (norm := abel) hd
  rcases P.edge h₁ h₂ h₃ (S:=2) (by norm_num) (by linarith only [hf]) with he | he
  · linarith [P.inside_test h (p.1.1,t.1.2)]
  linarith [P.inside_test h (t.1.1,p.1.2)]

theorem uniform_exact (h : ∀ p, P.loss p ≤ 1) : FD.h ⊥ P.labels = 0 := by
  apply h_zero
  intro p t he
  exact P.unique (P.all_pass h _) (P.all_pass h _) he (P.same_a he h)

theorem after_finest [Nonempty X] [Nonempty Y] : h ⊥ (P.cells 0 ⊓ P.labels) ≤
    log 2 + (2 * avg P.loss) * log (Fintype.card (Point X Y Z)) := by
  let D := ((Finset.univ ×ˢ Finset.univ) \ P.rect Finset.univ Finset.univ) ×ˢ
    (Finset.univ : Finset Z)
  let f (p : Point X Y Z) := if p ∈ D then (1:ℝ) else 0
  have h₁ : qty D ≤ 2 * ∑ p, P.loss p := by
    have hs := qty_compl (P.rect_le Finset.univ Finset.univ)
    have ht := total_test P (Finset.univ ×ˢ Finset.univ)
    have hh := (eq_sub_of_add_eq hs).le.trans (P.drop_rect _ _)
    unfold D
    rw [qty_mul]
    refine (mul_le_mul_of_nonneg_right hh (qty_nn _)).trans_eq ?_
    rw [mul_assoc,ht]
    simp [Finset.univ_product_univ]
  have h₂ : avg f ≤ 2 * avg P.loss := by
    rw [avg,avg,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [f,qty] using h₁
  have ht (p) (hp : f p < 1) : p.1 ∈ P.rect Finset.univ Finset.univ := by
    by_contra hn
    have h : p ∈ D := Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,hn⟩,Finset.mem_univ _⟩
    simp [f,h] at hp
  refine (h_fano _ _ (p:=f) (fun p => by unfold f;split <;> norm_num) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂
      (log_nonneg (by exact_mod_cast (Fintype.card_pos (α:=Point X Y Z))))))
  intro p t he hp hu
  have hh : bin 0 (P.a p.1.1) = bin 0 (P.a t.1.1) := congrArg Prod.fst
    (show P.block 0 p = P.block 0 t from he.1)
  simp only [bin,pow_zero,inv_one,one_smul] at hh
  exact P.unique (ht p hp) (ht t hu) he.2 ((P.intA _).eq.symm.trans
    ((congrArg real hh).trans (P.intA _).eq))

end ThreeSensors.Cross.Board

end
