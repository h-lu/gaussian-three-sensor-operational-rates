module

public import Rates.Dim

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

open Submodule

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem subspace_of_dim (P : Submodule ℝ V) {h : ℕ} (hh : h ≤ finrank ℝ P) :
    ∃ E : Submodule ℝ V, E ≤ P ∧ finrank ℝ E = h := by
  induction h with
  | zero => exact ⟨⊥,bot_le,finrank_bot ..⟩
  | succ h ih =>
    obtain ⟨E,he,hd⟩ := ih (by omega)
    have hlt : E < P := lt_of_le_of_ne he (by intro e; rw [e] at hd; omega)
    obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt hlt
    exact ⟨E ⊔ ℝ ∙ x,sup_le he ((span_singleton_le_iff_mem ..).mpr hx),
      by rw [finrank_sup_span_singleton hn,hd]⟩

omit [FiniteDimensional ℝ V] in
theorem rel_complement {A B : Submodule ℝ V} (h : A ≤ B) :
    ∃ C : Submodule ℝ V, Disjoint A C ∧ A ⊔ C = B := by
  obtain ⟨D,hD⟩ := A.exists_isCompl
  exact ⟨D ⊓ B, hD.disjoint.mono_right inf_le_left,
    by rw [← sup_inf_assoc_of_le D h,hD.sup_eq_top, top_inf_eq]⟩

omit [FiniteDimensional ℝ W] in
theorem subspace_inj (P : Submodule ℝ V) (f : V →ₗ[ℝ] W)
    {h : ℕ} (hh : h ≤ finrank ℝ (P.map f)) :
    ∃ E : Submodule ℝ V, E ≤ P ∧ finrank ℝ E = h ∧ ∀ x ∈ E, f x = 0 → x = 0 := by
  obtain ⟨D,hD,he⟩ := rel_complement (show P ⊓ f.ker ≤ P from inf_le_left)
  have hd := dim_add_of_disjoint hD
  rw [he] at hd
  have := dim_map_ker P f
  obtain ⟨E,hE,hdE⟩ := subspace_of_dim D (h:=h) (by omega)
  have hEP := hE.trans (le_sup_right.trans_eq he)
  refine ⟨E,hEP,hdE, fun x hx hf => ?_⟩
  exact Submodule.disjoint_def.mp hD x ⟨hEP hx,hf⟩ (hE hx)

theorem quotient_to_vec (K : Submodule ℝ V) {k : ℕ}
    (hk : finrank ℝ K + k = finrank ℝ V) :
    ∃ F : V →ₗ[ℝ] Vec k, Function.Surjective F ∧ F.ker = K := by
  let e : (V ⧸ K) ≃ₗ[ℝ] Vec k := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_euclideanSpace_fin]
    have := K.finrank_quotient_add_finrank
    omega)
  exact ⟨e.toLinearMap.comp K.mkQ, e.surjective.comp K.mkQ_surjective,
    by rw [LinearEquiv.ker_comp,Submodule.ker_mkQ]⟩

theorem flag_point {E H T A : Submodule ℝ V} (hE : E ≤ T) (hd : Disjoint E H) (h : T < A) :
    ∃ x ∈ A, x ∉ T ∧ Disjoint E (H ⊔ ℝ ∙ x) := by
  obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt h
  by_cases hmem : x ∈ E ⊔ H
  · obtain ⟨e,he,y,hy,rfl⟩ := Submodule.mem_sup.mp hmem
    have het := hE he
    refine ⟨y,by simpa using A.sub_mem hx (h.le het),
      fun h' => hn (T.add_mem het h'), ?_⟩
    rwa [sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr hy)]
  · have hxH : x ∉ H := fun h => hmem (Submodule.mem_sup_right h)
    have hf := finrank_sup_add_finrank_inf_eq E (H ⊔ ℝ ∙ x)
    rw [← sup_assoc,finrank_sup_span_singleton hmem,dim_add_of_disjoint hd,
      finrank_sup_span_singleton hxH] at hf
    exact ⟨x,hx,hn,disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))⟩

/-- Enlarge the common intersection by just a line. Prefer the smallest member
of the nested sequence A ∩ B, A, V strictly larger than the common part. -/
theorem flag_line (A B C : Submodule ℝ V) {E H : Submodule ℝ V}
    (hE : E ≤ A ⊓ B ⊓ C) (hd : Disjoint E H)
    (h : finrank ℝ ↥(A ⊓ B ⊓ C) < finrank ℝ V) :
    ∃ x ∉ A ⊓ B ⊓ C, Disjoint E (H ⊔ ℝ ∙ x) ∧ (A ⊔ ℝ ∙ x) ⊓ (B ⊔ ℝ ∙ x) ⊓ (C ⊔ ℝ ∙ x) =
      (A ⊓ B ⊓ C) ⊔ ℝ ∙ x := by
  have aux (x : V) : (A ⊓ B ⊓ C) ⊔ ℝ ∙ x ≤
      (A ⊔ ℝ ∙ x) ⊓ (B ⊔ ℝ ∙ x) ⊓ (C ⊔ ℝ ∙ x) :=
    sup_le (inf_le_inf (inf_le_inf le_sup_left le_sup_left) le_sup_left)
      (le_inf (le_inf le_sup_right le_sup_right) le_sup_right)
  by_cases h1 : A ⊓ B ⊓ C = A ⊓ B
  · by_cases h2 : A ⊓ B = A
    · have ht : A ⊓ B ⊓ C < ⊤ := lt_of_le_of_ne le_top (by
        intro e; rw [e,dim_top] at h; omega)
      obtain ⟨x,_,hn,hdis⟩ := flag_point hE hd ht
      refine ⟨x,hn,hdis,le_antisymm ?_ (aux x)⟩
      rw [h1,h2]
      exact inf_le_left.trans inf_le_left
    · obtain ⟨x,hx,hn,hdis⟩ := flag_point (hE.trans inf_le_left) hd (lt_of_le_of_ne inf_le_left h2)
      have hl := (span_singleton_le_iff_mem ..).mpr hx
      refine ⟨x,by rwa [h1],hdis,le_antisymm ?_ (aux x)⟩
      rw [h1,sup_eq_left.mpr hl, ← inf_sup_assoc_of_le B hl]
      exact inf_le_left
  · obtain ⟨x,hx,hn,hdis⟩ := flag_point hE hd (lt_of_le_of_ne inf_le_left h1)
    have hl := (span_singleton_le_iff_mem ..).mpr hx
    refine ⟨x,hn,hdis,?_⟩
    rw [sup_eq_left.mpr (hl.trans inf_le_left),sup_eq_left.mpr (hl.trans inf_le_right),
      ← inf_sup_assoc_of_le C hl]

theorem extend_kernel (A B C E K D : Submodule ℝ V)
    (he : (A ⊔ K) ⊓ (B ⊔ K) ⊓ (C ⊔ K) = E ⊔ K)
    (hd : Disjoint E (D ⊔ K)) (m : ℕ) (hlo : finrank ℝ K ≤ m)
    (hhi : finrank ℝ E + m ≤ finrank ℝ V) :
    ∃ N : Submodule ℝ V, K ≤ N ∧ finrank ℝ N = m ∧ Disjoint E (D ⊔ N) ∧
      (A ⊔ N) ⊓ (B ⊔ N) ⊓ (C ⊔ N) = E ⊔ N := by
  induction m, hlo using Nat.le_induction with
  | base => exact ⟨K,le_rfl,rfl,hd,he⟩
  | succ m hm ih =>
    obtain ⟨N, hN,hmN,hdN,hI⟩ := ih (by omega)
    have hl : finrank ℝ ↥((A ⊔ N) ⊓ (B ⊔ N) ⊓ (C ⊔ N)) < finrank ℝ V := by
      rw [hI,dim_add_of_disjoint (hdN.mono_right le_sup_right),hmN]
      omega
    obtain ⟨x,hx,hdis,heq⟩ := flag_line _ _ _ (le_sup_left.trans_eq hI.symm) hdN hl
    rw [hI] at hx heq
    have hxN : x ∉ N := fun h => hx (Submodule.mem_sup_right h)
    refine ⟨N ⊔ ℝ ∙ x, hN.trans le_sup_left,
      by rw [finrank_sup_span_singleton hxN,hmN], ?_, by simpa only [sup_assoc] using heq⟩
    rwa [← sup_assoc]

end ThreeSensors

end
