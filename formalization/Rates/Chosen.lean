module

public import Rates.Flags
public import Rates.RowBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Observations

variable (O : Observations)

open Submodule

theorem private01 {q : ℝ} (h1 : q ≠ 1) : O.R 0 ⊓ O.R 1 ≤ O.Dq q := by
  intro x hx
  apply ((O.Dq q).smul_mem_iff (sub_ne_zero.mpr h1.symm)).mp
  refine ⟨(x,x),⟨⟨hx.2,hx.1⟩,show x-x ∈ O.R 2 by simp⟩,?_⟩
  rw [sub_smul,one_smul]
  rfl

theorem private12 {q : ℝ} (h0 : q ≠ 0) : O.R 1 ⊓ O.R 2 ≤ O.Dq q := by
  intro x hx
  apply ((O.Dq q).smul_mem_iff (neg_ne_zero.mpr h0)).mp
  refine ⟨(x,0),⟨⟨hx.1,(O.R 0).zero_mem⟩,show x-0 ∈ O.R 2 by simpa using
    (show x ∈ O.R 2 from hx.2)⟩,?_⟩
  simp

abbrev fstMap : (O.X × O.X) →ₗ[ℝ] O.X := LinearMap.fst ℝ _ _

theorem choose_lifts {q : ℝ} (h0 : q ≠ 0) (h1 : q ≠ 1) {h : ℕ} (hh : h ≤ O.cycles) :
    ∃ P : Submodule ℝ (O.X × O.X), P ≤ O.lifts ∧ finrank ℝ P = h ∧
      Disjoint (P.map O.fstMap) (O.Dq q) ∧ finrank ℝ (P.map O.fstMap) = h := by
  rw [← O.cycles_quot h0 h1,leftL, ← Submodule.map_comp] at hh
  obtain ⟨P,hP,hd,hi⟩ := subspace_inj _ _ hh
  have hker : ∀ p ∈ P, p.1 ∈ O.Dq q → p = 0 :=
    fun p hp h => hi p hp ((Submodule.Quotient.mk_eq_zero _).mpr h)
  refine ⟨P,hP,hd,Submodule.disjoint_def.mpr ?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ hz
    rw [hker p hp hz,map_zero]
  · exact (dim_map_eq P O.fstMap (fun p hp he => hker _ hp (by
      change O.fstMap p ∈ O.Dq q
      rw [he]
      exact (O.Dq q).zero_mem))).trans hd

variable {O} {q : ℝ} {P : Submodule ℝ (O.X × O.X)}

theorem delta_mod (hP : P ≤ O.lifts) (p : O.X × O.X) (hp : p ∈ P) :
    O.delta q p - (1-q) • p.1 ∈ O.R 2 := by
  have eq : O.delta q p - (1-q) • p.1 = -(p.1-p.2) := by
    rw [delta_apply]
    module
  rw [eq]
  exact (O.R 2).neg_mem (hP hp).2

theorem chosen_le (h0 : q ≠ 0) (h1 : q ≠ 1) (hP : P ≤ O.lifts) :
    let E := P.map O.fstMap
    let K := P.map (O.delta q)
    E ≤ (O.R 0 ⊔ K) ⊓ (O.R 1 ⊔ K) ⊓ (O.R 2 ⊔ K) := by
  intro E K z hz
  obtain ⟨p,hp,rfl⟩ := hz
  have hL := hP hp
  have hK : O.delta q p ∈ K := ⟨p,hp,rfl⟩
  refine ⟨⟨?_,Submodule.mem_sup_left hL.1.1⟩,?_⟩
  · apply ((O.R 0 ⊔ K).smul_mem_iff h0).mp
    change q • p.1 ∈ O.R 0 ⊔ K
    convert (O.R 0 ⊔ K).sub_mem
      (Submodule.mem_sup_left (show p.2 ∈ O.R 0 from hL.1.2)) (Submodule.mem_sup_right hK) using 1
    simp
  · apply ((O.R 2 ⊔ K).smul_mem_iff (sub_ne_zero.mpr h1.symm)).mp
    change (1-q) • p.1 ∈ O.R 2 ⊔ K
    simpa using (O.R 2 ⊔ K).sub_mem (Submodule.mem_sup_right hK)
      (Submodule.mem_sup_left (delta_mod (q:=q) hP p hp))

theorem private_chosen_zero (h0 : q ≠ 0) (h1 : q ≠ 1) (hP : P ≤ O.lifts)
    (hd : Disjoint (P.map O.fstMap) (O.Dq q)) (z : O.X)
    (hz : z ∈ O.R 0 ⊓ O.R 1) (hk : z ∈ O.R 2 ⊔ P.map (O.delta q)) : z = 0 := by
  obtain ⟨c,hc,_,⟨p,hp,rfl⟩,eq⟩ := Submodule.mem_sup.mp hk
  have s := sub_ne_zero.mpr h1.symm
  have hw : z - (1-q) • p.1 ∈ O.R 1 ⊓ O.R 2 := by
    refine ⟨(O.R 1).sub_mem hz.2 ((O.R 1).smul_mem _ (hP hp).1.1),?_⟩
    rw [← eq, add_sub_assoc]
    exact (O.R 2).add_mem hc (delta_mod hP p hp)
  have hm : p.1 ∈ O.Dq q := by
    apply ((O.Dq q).smul_mem_iff s).mp
    simpa using (O.Dq q).sub_mem (O.private01 h1 hz) (O.private12 h0 hw)
  have hfst : p.1 = 0 := Submodule.disjoint_def.mp hd p.1 ⟨p,hp,rfl⟩ hm
  rw [hfst,smul_zero,sub_zero] at hw
  exact O.joint_injective hz.1 hz.2 hw.2

theorem chosen_eq (h0 : q ≠ 0) (h1 : q ≠ 1) (hP : P ≤ O.lifts)
    (hd : Disjoint (P.map O.fstMap) (O.Dq q)) :
    let E := P.map O.fstMap
    let K := P.map (O.delta q)
    (O.R 0 ⊔ K) ⊓ (O.R 1 ⊔ K) ⊓ (O.R 2 ⊔ K) = E ⊔ K := by
  intro E K
  let T := (O.R 0 ⊔ K) ⊓ (O.R 1 ⊔ K) ⊓ (O.R 2 ⊔ K)
  have ht : E ⊔ K ≤ T := sup_le (chosen_le h0 h1 hP)
    (le_inf (le_inf le_sup_right le_sup_right) le_sup_right)
  refine le_antisymm ?_ ht
  intro z hz
  obtain ⟨a,ha,k,hk,rfl⟩ := Submodule.mem_sup.mp (show z ∈ O.R 0 ⊔ K from hz.1.1)
  have hat : a ∈ T := by simpa using T.sub_mem hz (ht (Submodule.mem_sup_right hk))
  obtain ⟨b,hb,_,⟨p,hp,rfl⟩,he⟩ := Submodule.mem_sup.mp (show a ∈ O.R 1 ⊔ K from hat.1.2)
  have hL := hP hp
  have hy : p.2 ∈ E ⊔ K :=
    Submodule.mem_sup.mpr ⟨q • p.1, E.smul_mem _ ⟨p,hp,rfl⟩,
      O.delta q p, ⟨p,hp,rfl⟩, add_sub_cancel _ _⟩
  have hw : a-p.2 ∈ O.R 0 ⊓ O.R 1 := by
    refine ⟨(O.R 0).sub_mem ha hL.1.2,?_⟩
    have e : a-p.2 = b - q • p.1 := by rw [← he,delta_apply]; abel
    rw [e]
    exact (O.R 1).sub_mem hb ((O.R 1).smul_mem q hL.1.1)
  have heq := private_chosen_zero h0 h1 hP hd _ hw (T.sub_mem hat (ht hy)).2
  exact (E ⊔ K).add_mem ((sub_eq_zero.mp heq).symm ▸ hy) (Submodule.mem_sup_right hk)

end ThreeSensors.Observations

end
