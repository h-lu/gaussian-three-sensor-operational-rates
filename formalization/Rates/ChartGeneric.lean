module

public import Rates.ChartNull
public import Rates.Strata

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

open MeasureTheory

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {k d : ℕ} (e : (Coord k × Coord d) ≃ₗ[ℝ] V) (G : Submodule ℝ V)

theorem chart_generic :
    ∀ᵐ x ∂(volume : Measure (ChartCoords k d)),
      Disjoint ((chartMap x).graph.map e.toLinearMap) G ∨
        (chartMap x).graph.map e.toLinearMap ⊔ G = ⊤ := by
  let H := G.comap e.toLinearMap
  filter_upwards [ae_goodEntry H] with x hx
  rw [← graphIn_range]
  by_cases h : ∀ u, (u,chartMap x u) ∈ H → u = 0
  · left
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨u,rfl⟩ hm
    rw [h u hm,map_zero]
  · right
    push Not at h
    obtain ⟨u,hu,hn⟩ := h
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    have hu1 : ∃ a : Coord k, a i = 1 ∧ (a,chartMap x a) ∈ H := by
      refine ⟨(u i)⁻¹ • u, by simp [hi], ?_⟩
      rw [map_smul]
      exact H.smul_mem _ hu
    let S := (graphIn e x).range ⊔ G
    have hunit (j : Fin d) : e (0,Pi.single j 1) ∈ S := by
      obtain ⟨v,hv⟩ := not_not.mp (fun he => hx i j ⟨hu1,he⟩)
      have hs : graphIn e x v ∈ S := Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
      have ht : e (v,chartMap x v - Pi.single j 1) ∈ S :=
        Submodule.mem_sup_right (show e _ ∈ G from hv)
      have hd := S.sub_mem hs ht
      rw [graphIn_apply,← map_sub] at hd
      simpa using hd
    have hv (v : Coord d) : e (0,v) ∈ S := by
      let f := e.toLinearMap.comp (LinearMap.inr ℝ (Coord k) (Coord d))
      change f v ∈ S
      rw [← (Pi.basisFun ℝ (Fin d)).sum_repr v, map_sum]
      refine S.sum_mem (fun j _ => ?_)
      rw [map_smul,Pi.basisFun_apply]
      exact S.smul_mem _ (hunit j)
    apply top_unique
    intro w _
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective w
    have ha : e (a,chartMap x a) ∈ S := Submodule.mem_sup_left
      (show graphIn e x a ∈ (graphIn e x).range from LinearMap.mem_range_self _ _)
    have hd := S.add_mem ha (hv (b - chartMap x a))
    rw [← map_add] at hd
    simpa using hd

end

namespace Observations

variable (O : Observations) {k : ℕ}

theorem ae_no_exception (e : O.Splitting k) :
    ∀ᵐ x ∂(volume : Measure (ChartCoords k (O.n-k))),
      ∀ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F → O.row F = O.plane k e x →
        ¬ ∃ q, (O.model F).Exception q := by
  have hg : ∀ᵐ x ∂(volume : Measure (ChartCoords k (O.n-k))), ∀ q : ℚ,
      Disjoint (O.plane k e x) (O.Gq q) ∨ O.plane k e x ⊔ O.Gq q = ⊤ :=
    ae_all_iff.mpr fun q => chart_generic e (O.Gq q)
  filter_upwards [hg] with x hx
  rintro F hf hr ⟨q,he⟩
  obtain ⟨h,h'⟩ := O.split_inter_bounds F hf he
  have hp : 0 < (O.model F).splitRank q :=
    lt_of_lt_of_le (Nat.sub_pos_of_lt he.2.2) he.gap_le_split
  have ha := hx q
  rw [← hr] at ha
  rcases ha with hd | ht
  · rw [hd.eq_bot,finrank_bot] at h
    omega
  · have hh := Submodule.finrank_sup_add_finrank_inf_eq (O.row F) (O.Gq q)
    rw [ht,dim_top,O.dual_dim,O.row_dim F hf,O.Gq_dim he.nonzero he.nonunit] at hh
    omega

end Observations

end ThreeSensors

end
