module

public import Rates.Cycles

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Observations

variable (O : Observations)

variable {k : ℕ} (F : O.X →ₗ[ℝ] Vec k)

theorem row_dim (hF : Function.Surjective F) : finrank ℝ (O.row F) = k := by
  have hf := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hF, dim_top, finrank_euclideanSpace_fin] at hf
  rw [O.row_ann]
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq F.ker
  omega

theorem model_valid (ho : O.Valid) (hF : Function.Surjective F) : (O.model F).Valid :=
  ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2, hF⟩

theorem model_dif (q : ℚ) :
    (O.model F).differenceSpace q = (O.Dq q).map F := by
  unfold Model.differenceSpace
  refine congrArg (Submodule.map ((O.model F).defect q)) (O.K_image F) |>.trans ?_
  change (O.lifts.map (F.prodMap F)).map (LinearMap.snd ℝ _ _ - (q:ℝ) • LinearMap.fst ℝ _ _) =
    (O.lifts.map (O.delta q)).map F
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro z
  change F z.2 - (q:ℝ) • F z.1 = F (z.2 - (q:ℝ) • z.1)
  rw [map_sub,map_smul]

def constrained (q : ℝ) : Submodule ℝ (O.X × O.X) :=
  O.lifts ⊓ F.ker.comap (O.delta q)

theorem mem_model_Z (q : ℝ) (u : Vec k) :
    u ∈ (O.model F).Z 1 q ↔ ∃ x y : O.X, (x,y) ∈ O.lifts ∧ F x = u ∧ F y = q • u := by
  refine ((O.model F).mem_Z_one q u).trans ?_
  refine (show (u,q • u) ∈ (O.model F).K 1 ↔ (u,q • u) ∈ O.lifts.map (F.prodMap F)
    from Iff.of_eq (congrArg (fun S : Submodule ℝ (Vec k × Vec k) => (u,q • u) ∈ S)
      (O.K_image F))).trans ?_
  simp only [Submodule.mem_map, Prod.exists, LinearMap.prodMap_apply, Prod.mk.injEq]

theorem model_Z (q : ℝ) :
    (O.model F).Z 1 q = (O.constrained F q).map (F.comp (LinearMap.fst ℝ _ _)) := by
  apply SetLike.ext
  intro z
  refine (O.mem_model_Z F q z).trans ?_
  constructor
  · rintro ⟨x,y,hp,rfl,hf⟩
    refine ⟨(x,y), ⟨hp,?_⟩,rfl⟩
    change F (y - q • x) = 0
    rw [map_sub,map_smul,hf,sub_self]
  · rintro ⟨⟨x,y⟩,⟨hp,he⟩,rfl⟩
    refine ⟨x,y,hp,rfl,?_⟩
    change F (y - q • x) = 0 at he
    rw [map_sub,map_smul,sub_eq_zero] at he
    exact he

theorem model_C :
    (O.model F).C = ((O.R 2).map F ⊓ (O.R 1).map F) ⊓ (O.R 0).map F :=
  (O.model F).C_eq

theorem model_split (q : ℚ) :
    (O.model F).splitRank q =
      finrank ℝ (((O.model F).Z 1 q).map ((O.Dq q).map F).mkQ) := by
  have hd : (O.model F).differenceSpace q = (O.Dq q).map F := O.model_dif F q
  unfold Model.splitRank
  let A : Submodule ℝ (Vec k) := (O.model F).Z 1 q
  have he := dim_quot_map A ((O.Dq q).map F)
  change finrank ℝ A - finrank ℝ ↥(A ⊓ (show Submodule ℝ (Vec k) from
    (O.model F).differenceSpace q)) = finrank ℝ (A.map ((O.Dq q).map F).mkQ)
  rw [show (show Submodule ℝ (Vec k) from (O.model F).differenceSpace q) = _ from hd]
  omega

theorem split_le_cycles {q : ℚ} (h0 : (q:ℝ) ≠ 0) (h1 : (q:ℝ) ≠ 1) :
    (O.model F).splitRank q ≤ O.cycles := by
  have hl : (O.model F).Z 1 q ≤ O.leftL.map F := by
    intro z hz
    obtain ⟨x,y,hxy,rfl,_⟩ := (O.mem_model_Z F q z).mp hz
    exact ⟨x,⟨(x,y),hxy,rfl⟩,rfl⟩
  rw [O.model_split F, ← O.cycles_quot h0 h1]
  refine le_trans (Submodule.finrank_mono (Submodule.map_mono hl)) ?_
  rw [← Submodule.map_comp]
  apply dim_restr_le
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,hx,rfl⟩

theorem split_le_vertical {q : ℚ} (h0 : (q:ℝ) ≠ 0) (h1 : (q:ℝ) ≠ 1) :
    (O.model F).splitRank q ≤ finrank ℝ ↥(O.Dq q ⊓ F.ker) := by
  have hd : finrank ℝ (O.constrained F q) = finrank ℝ ↥(O.Dq q ⊓ F.ker) := by
    rw [Dq,Submodule.map_inf_eq_map_inf_comap]
    exact (dim_map_eq (O.constrained F q) (O.delta q)
      (fun p hp => O.delta_inj h0 h1 p hp.1)).symm
  refine le_trans (Nat.sub_le _ _) ?_
  rw [← hd, O.model_Z]
  exact Submodule.finrank_map_le (F.comp (LinearMap.fst ℝ O.X O.X)) (O.constrained F q)

theorem split_le_inter (hF : Function.Surjective F) (q : ℚ) :
    (O.model F).splitRank q ≤ finrank ℝ ↥(O.row F ⊓ O.Gq q) := by
  rw [O.model_split F]
  have hm := Submodule.finrank_le (((O.model F).Z 1 q).map ((O.Dq q).map F).mkQ)
  have hf : finrank ℝ (F.ker ⊔ O.Dq q : Submodule ℝ O.X) =
      finrank ℝ F.ker + finrank ℝ ((O.Dq q).map F) := by
    have := dim_map_ker (O.Dq q) F
    rw [sup_comm]
    have := Submodule.finrank_sup_add_finrank_inf_eq (O.Dq q) F.ker
    omega
  rw [row_ann, Gq, ← Submodule.dualAnnihilator_sup_eq]
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (F.ker ⊔ O.Dq q)
  have he := ((O.Dq q).map F).finrank_quotient_add_finrank
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hF,dim_top] at hr
  omega

theorem split_inter_bounds (hF : Function.Surjective F) {q : ℚ} (he : (O.model F).Exception q) :
    (O.model F).splitRank q ≤ finrank ℝ ↥(O.row F ⊓ O.Gq q) ∧
    (O.model F).splitRank q + k + O.g ≤ O.n + finrank ℝ ↥(O.row F ⊓ O.Gq q) := by
  refine ⟨O.split_le_inter F hF q, ?_⟩
  have hq := O.Gq_dim he.nonzero he.nonunit
  have h := O.split_le_vertical F (q:=q) he.nonzero he.nonunit
  have hf : k + finrank ℝ F.ker = O.n := by
    have aux := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hF,dim_top,finrank_euclideanSpace_fin] at aux
    exact aux
  have hg : finrank ℝ (O.Dq q) + finrank ℝ (O.Gq q) = O.n :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq _
  have hr : finrank ℝ ↥(O.Dq q ⊔ F.ker) + finrank ℝ ↥(O.row F ⊓ O.Gq q) = O.n := by
    rw [row_ann,Gq, inf_comm, ← Submodule.dualAnnihilator_sup_eq]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq _
  have := Submodule.finrank_sup_add_finrank_inf_eq (O.Dq q) F.ker
  omega

theorem split_upper (hF : Function.Surjective F) {q : ℚ} (he : (O.model F).Exception q) :
    (O.model F).splitRank q ≤ min O.cycles (min k (O.n - k)) := by
  obtain ⟨h,h'⟩ := O.split_inter_bounds F hF he
  refine le_min (O.split_le_cycles F (q:=q) he.nonzero he.nonunit) (le_min ?_ ?_)
  · exact h.trans ((Submodule.finrank_mono inf_le_left).trans_eq (O.row_dim F hF))
  · have hg : finrank ℝ ↥(O.row F ⊓ O.Gq q) ≤ O.g :=
      (Submodule.finrank_mono inf_le_right).trans_eq (O.Gq_dim he.nonzero he.nonunit)
    omega

theorem gaps_upper : O.gaps k ⊆
    (fun h : ℕ => (h : ℝ)) '' Set.Iic (min O.cycles (min k (O.n - k))) := by
  rintro _ ⟨F,hF,rfl⟩
  by_cases h : ∃ q, (O.model F).Exception q
  · obtain ⟨q,hq⟩ := h
    exact ⟨_, hq.gap_le_split.trans (O.split_upper F hF hq), hq.gap_formula.symm⟩
  · exact ⟨0,Nat.zero_le _, by simp [((O.model F).gap_eq_zero).mpr h]⟩

theorem intersects_excess (hF : Function.Surjective F) {h : ℕ} (hh : 1 ≤ h)
    (hgap : (h:ℝ) ≤ (O.model F).gap) :
    ∃ q : ℚ, (O.model F).Exception q ∧
      h ≤ finrank ℝ ↥(O.row F ⊓ O.Gq q) ∧
      h + k + O.g ≤ O.n + finrank ℝ ↥(O.row F ⊓ O.Gq q) := by
  have hp : (O.model F).gap ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (show 0 < h from hh)) hgap)
  rw [ne_eq, Model.gap_eq_zero,not_not] at hp
  obtain ⟨q,he⟩ := hp
  obtain ⟨hd,hd'⟩ := O.split_inter_bounds F hF he
  rw [he.gap_formula] at hgap
  have hr : h ≤ (O.model F).splitRank q :=
    le_trans (by exact_mod_cast hgap) he.gap_le_split
  exact ⟨q,he,hr.trans hd, by omega⟩

end ThreeSensors.Observations

end
