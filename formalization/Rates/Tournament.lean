module

public import Rates.Counting

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {X : Type}

/-- One-sided order. Ties may point both ways. -/
theorem tournament (E : X → X → Prop) (n : ℕ) (S : Finset X)
    (h : 2^n ≤ S.card) (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y ∨ E y x) :
    ∃ f : Fin (n+1) → X, (∀ i, f i ∈ S) ∧ ∀ i j, i < j → E (f i) (f j) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) h)
    exact ⟨fun _ => x,fun _ => hx,by intro i j h;omega⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h)
    let A := (S.erase x).filter (E x)
    let B := (S.erase x).filter (fun y => ¬ E x y)
    have he : A.card + B.card = (S.erase x).card := Finset.card_filter_add_card_filter_not _
    have hs {T : Finset X} (ht : T ⊆ S) (hT : 2^n ≤ T.card) :=
      ih T hT fun a ha b hb => hc _ (ht ha) _ (ht hb)
    by_cases ha : 2^n ≤ A.card
    · have hu : A ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨f,hf,ho⟩ := hs hu ha
      refine ⟨Fin.cons x f,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hx
        | succ i => simpa only [Fin.cons_succ] using hu (hf i)
      intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa only [Fin.cons_zero,Fin.cons_succ] using (Finset.mem_filter.mp (hf j)).2
        | succ i => simpa only [Fin.cons_succ] using ho i j (Fin.succ_lt_succ_iff.mp hij)
    have hb : 2^n ≤ B.card := by rw [pow_succ] at h;have := Finset.card_erase_add_one hx;omega
    have hu : B ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    obtain ⟨f,hf,ho⟩ := hs hu hb
    refine ⟨Fin.snoc f x,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hx
      | cast i => simpa only [Fin.snoc_castSucc] using hu (hf i)
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last,Fin.snoc_castSucc]
        have hh := Finset.mem_filter.mp (hf i)
        exact (hc _ (hu (hf i)) _ hx (Finset.mem_erase.mp hh.1).1).resolve_right hh.2
      | cast j => simpa only [Fin.snoc_castSucc] using ho i j (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- A maximal collection has injective evaluations at each position.
Deleting every used entry leaves no ordered list of length five. -/
theorem remove_lists [Fintype X] (E : X → X → Prop) (S : Finset X) :
    ∃ (F : Finset (Fin 5 → X)) (R : Finset X),
      (∀ i, Set.InjOn (fun v : Fin 5 → X => v i) F) ∧
      (∀ v ∈ F, (∀ i, v i ∈ S) ∧ ∀ i j, i < j → E (v i) (v j)) ∧
      R ⊆ S ∧ qty R ≤ 5 * qty F ∧
      ∀ T ⊆ S, (∀ x ∈ T, x ∉ R) → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → E x y ∨ E y x) →
        T.card ≤ 15 := by
  let P (F : Finset (Fin 5 → X)) := (∀ i, Set.InjOn (fun v : Fin 5 → X => v i) F) ∧
      ∀ v ∈ F, (∀ i, v i ∈ S) ∧ ∀ i j, i < j → E (v i) (v j)
  let G := Finset.univ.filter P
  obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image G Finset.card
    (by refine ⟨∅,?_⟩;simp [G,P])
  obtain ⟨hi,hv⟩ := (Finset.mem_filter.mp hF).2
  let R := F.biUnion (fun v => Finset.univ.image v)
  have hR (v) (hv : v ∈ F) (i) : v i ∈ R :=
    Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  refine ⟨F,R,hi,hv,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv',hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hv v hv').1 i
  · refine qty_union_le.trans ((Finset.sum_le_sum (fun v (_ : v ∈ F) =>
      qty_image_le Finset.univ v)).trans_eq ?_)
    simp [qty,mul_comm]
  intro T ht hn he
  by_contra! h
  obtain ⟨v,hv',ho⟩ := tournament E 4 T (by omega) he
  have hn' (i) (f) (hf : f ∈ F) : v i ≠ f i := fun e => hn _ (hv' i) (e ▸ hR f hf i)
  have hvi : v ∉ F := fun h => hn' 0 v h rfl
  have hG : insert v F ∈ G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · intro i f hf g hg e
      change f i = g i at e
      rcases Finset.mem_insert.mp hf with hf' | hf' <;> rcases Finset.mem_insert.mp hg with hg' | hg'
      · exact hf'.trans hg'.symm
      · rw [hf'] at e;exact (hn' i _ hg' e).elim
      · rw [hg'] at e;exact (hn' i _ hf' e.symm).elim
      exact hi i hf' hg' e
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact ⟨fun i => ht (hv' i),ho⟩
    exact hv f hf
  have := hmax _ hG
  rw [Finset.card_insert_of_notMem hvi] at this
  omega

end ThreeSensors.Cross

end
