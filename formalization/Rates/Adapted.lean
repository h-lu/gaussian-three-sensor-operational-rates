module

public import Rates.Chart

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

open Submodule

omit [FiniteDimensional ℝ V] in
theorem adapted_complement (P G : Submodule ℝ V) :
    ∃ Q : Submodule ℝ V, IsCompl P Q ∧ (P ⊓ G) ⊔ (Q ⊓ G) = G := by
  obtain ⟨L,hD,hG⟩ := rel_complement (show P ⊓ G ≤ G from inf_le_right)
  have hl : L ≤ G := le_sup_right.trans_eq hG
  have hp : Disjoint P L := Submodule.disjoint_def.mpr
    fun x hx h => Submodule.disjoint_def.mp hD x ⟨hx,hl h⟩ h
  obtain ⟨N,hN⟩ := (P ⊔ L).exists_isCompl
  refine ⟨L ⊔ N, IsCompl.of_eq ?_ (by rw [← sup_assoc,hN.sup_eq_top]),
    le_antisymm (sup_le inf_le_right inf_le_right) ?_⟩
  · apply disjoint_iff.mp
    apply Submodule.disjoint_def.mpr
    intro x hx he
    obtain ⟨l,hl,n,hn,rfl⟩ := Submodule.mem_sup.mp he
    have hmem : n ∈ P ⊔ L := by
      simpa using (P ⊔ L).sub_mem (mem_sup_left hx) (mem_sup_right hl)
    have := Submodule.disjoint_def.mp hN.disjoint _ hmem hn
    subst n
    rw [add_zero] at hx ⊢
    exact Submodule.disjoint_def.mp hp _ hx hl
  · exact hG.ge.trans (sup_le_sup_left (le_inf le_sup_left hl) _)

omit [FiniteDimensional ℝ V] in
theorem adapted_mem {P Q G : Submodule ℝ V} (h : IsCompl P Q)
    (he : (P ⊓ G) ⊔ (Q ⊓ G) = G) {x y : V} (hx : x ∈ P) (hy : y ∈ Q) :
    x + y ∈ G ↔ x ∈ G ∧ y ∈ G := by
  refine ⟨fun hm => ?_,fun hh => G.add_mem hh.1 hh.2⟩
  obtain ⟨a,⟨ha,hga⟩,b,⟨hb,hgb⟩,hs⟩ := mem_sup.mp (he.ge hm)
  have e : a - x = y - b := by rw [sub_eq_sub_iff_add_eq_add]; exact hs.trans (add_comm _ _)
  have ex := Submodule.disjoint_def.mp h.disjoint _ (P.sub_mem ha hx)
    (by rw [e]; exact Q.sub_mem hy hb)
  have hax := sub_eq_zero.mp ex
  subst a
  have := add_left_cancel hs
  subst b
  exact ⟨hga,hgb⟩

variable {k d : ℕ}

structure Adapted (P G : Submodule ℝ V) (e : (Coord k × Coord d) ≃ₗ[ℝ] V)
    (A : Submodule ℝ (Coord k)) (B : Submodule ℝ (Coord d)) : Prop where
  zero : (chartMap (0 : ChartCoords k d)).graph.map e.toLinearMap = P
  firstDim : finrank ℝ A = finrank ℝ ↥(P ⊓ G)
  secondDim : finrank ℝ A + finrank ℝ B = finrank ℝ G
  split : ∀ u v, e (u,v) ∈ G ↔ u ∈ A ∧ v ∈ B

theorem adapted_exists (P G : Submodule ℝ V)
    (hk : finrank ℝ P = k) (hd : k+d = finrank ℝ V) :
    ∃ (e : (Coord k × Coord d) ≃ₗ[ℝ] V) (A : Submodule ℝ (Coord k))
      (B : Submodule ℝ (Coord d)), Adapted P G e A B := by
  obtain ⟨Q,hQ,hG⟩ := adapted_complement P G
  have hq := dim_add_of_isCompl hQ
  let a : Coord k ≃ₗ[ℝ] P := LinearEquiv.ofFinrankEq _ _ (by rw [dim_coord,hk])
  let b : Coord d ≃ₗ[ℝ] Q := LinearEquiv.ofFinrankEq _ _ (by rw [dim_coord];omega)
  let e := (LinearEquiv.prodCongr a b).trans (P.prodEquivOfIsCompl Q hQ)
  let X := P.subtype.comp a.toLinearMap
  let Y := Q.subtype.comp b.toLinearMap
  have hx : X.range = P := by
    change (P.subtype.comp a.toLinearMap).range = P
    rw [LinearMap.range_comp,
      LinearMap.range_eq_top.mpr a.surjective,Submodule.map_top,Submodule.range_subtype]
  have hy : Y.range = Q := by
    change (Q.subtype.comp b.toLinearMap).range = Q
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr b.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have ee (u : Coord k) (v : Coord d) : e (u,v) = X u + Y v := by
    simp [e,Submodule.coe_prodEquivOfIsCompl',X,Y]
  have dimX : finrank ℝ (G.comap X) = finrank ℝ ↥(P ⊓ G) := by
    rw [← hx,← Submodule.map_comap_eq]
    exact (dim_map_eq _ _ (fun v _ hz =>
      (P.subtype_injective.comp a.injective) (show X v = X 0 by rwa [map_zero]))).symm
  have dimY : finrank ℝ (G.comap Y) = finrank ℝ ↥(Q ⊓ G) := by
    rw [← hy,← Submodule.map_comap_eq]
    exact (dim_map_eq _ _ (fun v _ hz =>
      (Q.subtype_injective.comp b.injective) (show Y v = Y 0 by rwa [map_zero]))).symm
  refine ⟨e,G.comap X,G.comap Y,?_,dimX,?_,?_⟩
  · rw [← graphIn_range]
    have eq : graphIn e 0 = X := by
      apply LinearMap.ext
      intro u
      have hz : chartMap (0 : ChartCoords k d) = 0 := map_zero (matrixToMap k d)
      rw [graphIn_apply,ee,hz,LinearMap.zero_apply,map_zero,add_zero]
    rwa [eq]
  · rw [dimX,dimY,← dim_add_of_disjoint (hQ.disjoint.mono inf_le_left inf_le_left),hG]
  · intro u v
    rw [ee]
    exact adapted_mem hQ hG (a u).2 (b v).2

omit [FiniteDimensional ℝ V] in
theorem Adapted.fiber {P G : Submodule ℝ V} {e : (Coord k × Coord d) ≃ₗ[ℝ] V}
    {A : Submodule ℝ (Coord k)} {B : Submodule ℝ (Coord d)}
    (h : Adapted P G e A B) (x : ChartCoords k d) :
    finrank ℝ ↥((chartMap x).graph.map e.toLinearMap ⊓ G) = finrank ℝ ↥(P ⊓ G) ↔
      x ∈ (block A B).ker := by
  rw [graph_inter,← h.firstDim,block_ker]
  have hl : G.comap (graphIn e x) ≤ A := fun v hv => ((h.split v _).mp hv).1
  constructor
  · intro he v hv
    have heq := Submodule.eq_of_le_of_finrank_eq hl he
    exact ((h.split v _).mp (show v ∈ G.comap (graphIn e x) from heq.ge hv)).2
  · intro hh
    have h' : A ≤ G.comap (graphIn e x) := fun v hv => (h.split v _).mpr ⟨hv,hh v hv⟩
    rw [le_antisymm hl h']

end ThreeSensors

end
