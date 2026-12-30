module

public import Rates.DyadicLetter

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.FD


variable {I J C K : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty C] [Nonempty K]

omit [Nonempty J] [Nonempty C] in
theorem count_given (P : Setoid (C × J)) (Q : C → Setoid J)
    (he : ∀ u v, P u v ↔ u.1 = v.1 ∧ Q u.1 u.2 v.2) (c : C) (x : J) :
    size P (c,x) = size (Q c) x := by
  unfold size
  congr 1
  refine Finset.card_bij' (fun y _ => y.2) (fun y _ => (c,y)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_cell,he] at hy
    exact (mem_cell _).mpr hy.2
  · intro y hy
    rw [mem_cell,he]
    exact ⟨rfl,(mem_cell _).mp hy⟩
  · rintro ⟨d,y⟩ hy
    rw [mem_cell,he] at hy
    exact Prod.ext hy.1 rfl
  · exact fun _ _ => rfl

omit [Nonempty I] [Nonempty J] [Nonempty C] in
theorem h_fibers (e : I ≃ C × J) (P L : Setoid I)
    (Q T : C → Setoid J)
    (hp : ∀ c x y, P (e.symm (c,x)) (e.symm (c,y)) ↔ Q c x y)
    (hl : ∀ u v, L (e.symm u) (e.symm v) ↔ u.1 = v.1 ∧ T u.1 u.2 v.2) :
    h P L = avg (fun c => h (Q c) (T c)) := by
  let R := Setoid.comap e.symm L
  let S := Setoid.comap e.symm P
  have hh : h P L = h S R := (h_equiv (P:=S) (L:=R) (Q:=P) (K:=L) e.symm (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).symm
  have hk (u v : C × J) :
      (S ⊓ R) u v ↔ u.1 = v.1 ∧ (Q u.1 ⊓ T u.1) u.2 v.2 := by
    rcases u with ⟨c,x⟩
    rcases v with ⟨d,y⟩
    change P _ _ ∧ L _ _ ↔ c = d ∧ Q c x y ∧ T c x y
    rw [hl]
    dsimp only
    by_cases hcd : c = d
    · subst d; simp [hp]
    simp [hcd]
  rw [hh,h_eq,avg_prod]
  apply avg_congr
  intro c
  rw [h_eq]
  exact avg_congr fun x => by rw [info,info,count_given R T hl,
    count_given _ (fun a => Q a ⊓ T a) hk]

@[instance_reducible] def center (e : I ≃ C × J × K) :=
  Setoid.ker fun x => (e x).1

omit [Nonempty I] [Nonempty C] in
theorem h_center (e : I ≃ C × J × K) (P L : Setoid I)
    (Q T : C → Setoid J)
    (hp : ∀ x y, (e x).1 = (e y).1 → (P x y ↔ Q (e x).1 (e x).2.1 (e y).2.1))
    (hl : ∀ x y, (e x).1 = (e y).1 → (L x y ↔ T (e x).1 (e x).2.1 (e y).2.1)) :
    h P (L ⊓ center e) = avg (fun c => h (Q c) (T c)) := by
  have hh : h P (L ⊓ center e) = avg (fun c =>
      h ((Q c).prod (⊤ : Setoid K)) ((T c).prod (⊤ : Setoid K))) := by
    apply h_fibers e
    · intro c x y
      have he := hp (e.symm (c,x)) (e.symm (c,y)) (by simp)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at he
      exact ⟨fun z => ⟨he.mp z,trivial⟩,fun z => he.mpr z.1⟩
    intro u v
    change L _ _ ∧ (e (e.symm u)).1 = (e (e.symm v)).1 ↔ _
    simp only [Equiv.apply_symm_apply]
    by_cases he : u.1 = v.1
    · have H := hl (e.symm u) (e.symm v) (by simpa using he)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at H
      exact ⟨fun z => ⟨z.2,H.mp z.1,trivial⟩,fun z => ⟨H.mpr z.2.1,z.1⟩⟩
    exact ⟨fun z => (he z.2).elim,fun z => (he z.1).elim⟩
  simpa only [h_prod,top_h,add_zero] using hh

omit [Nonempty I] in
theorem projected (e : I ≃ C × J × K) :
    h (Setoid.ker (fun x => (e x).2.1)) (center e) = Real.log (Fintype.card J) := by
  have hh := h_center e (Setoid.ker (fun x => (e x).2.1)) ⊤
    (fun _ => ⊥) (fun _ => ⊤) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  simpa only [top_inf_eq,h_top,H_bot,avg_const] using hh

end ThreeSensors.FD

end
