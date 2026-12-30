module

public import Rates.Private

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

variable (σ : Equiv.Perm Sensor)


abbrev mulDim (i : Sensor) := finrank ℝ (M.piece σ i)
abbrev spanDim := finrank ℝ (M.privateSpan σ)
abbrev relDim := finrank ℝ (M.privateRelations σ)
abbrev mStar := finrank ℝ ((M.altFiber σ).map (M.halfDifference σ).mkQ)
abbrev jStar := finrank ℝ ((M.altFiber σ).map (M.privateSpan σ).mkQ)

theorem rel_rank :
    M.spanDim σ + M.relDim σ = M.mulDim σ 0 + M.mulDim σ 1 + M.mulDim σ 2 := by
  let f := LinearMap.piMap fun i => (M.piece σ i).subtype
  let g : (Sensor → Vec M.s) →ₗ[ℝ] Vec M.s := ∑ i, LinearMap.proj i
  have hi : Function.Injective f := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  have he (v) : v ∈ f.range ↔ ∀ i, v i ∈ M.piece σ i :=
    ⟨by rintro ⟨w,rfl⟩;exact fun i => (w i).property,fun h => ⟨fun i => ⟨v i,h i⟩,rfl⟩⟩
  have hg (v) : g v = v 0 + v 1 + v 2 := by simp [g,Fin.sum_univ_three]
  have hr : f.range.map g = M.privateSpan σ := by
    ext x
    simp only [Submodule.mem_map,he,hg,M.mem_span]
  have hk : f.range ⊓ g.ker = M.privateRelations σ := by
    ext v
    rw [Submodule.mem_inf,he,LinearMap.mem_ker,hg]
    exact ⟨fun hv => (M.mem_rel σ v).mpr ⟨fun i => M.piece_le σ i (hv.1 i),hv.2⟩,
      fun h => ⟨fun i => ⟨v,h,rfl⟩,((M.mem_rel σ v).mp h).2⟩⟩
  have h := dim_map_ker f.range g
  rw [hr,hk,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype,Fin.sum_univ_three] at h
  exact h

theorem half_rank :
    finrank ℝ (M.halfDifference σ) + M.τ = M.relDim σ := by
  let f : (Sensor → Vec M.s) →ₗ[ℝ] Vec M.s :=
    (1/2:ℝ) • ((LinearMap.proj (0:Sensor) : (Sensor → Vec M.s) →ₗ[ℝ] Vec M.s) - LinearMap.proj 1)
  let R := M.privateRelations σ ⊓ f.ker
  have pair (v) (hv : v ∈ R) : v 0 = v 1 ∧ v 2 = (-2:ℝ) • v 0 := by
    have ht := ((M.mem_rel σ v).mp hv.1).2
    have hz : (1/2:ℝ) • (v 0 - v 1) = 0 := hv.2
    have he := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))
    rw [← he] at ht
    refine ⟨he,?_⟩
    rw [eq_neg_of_add_eq_zero_right ht]
    module
  have hk : finrank ℝ R = M.τ := by
    apply le_antisymm
    · apply dim_congr (LinearMap.proj 0)
      · intro v hv
        have hh := ((M.mem_rel σ v).mp hv.1).1
        obtain ⟨h₁,h₂⟩ := pair v hv
        rw [M.mem_P₀_perm σ]
        intro i
        change v 0 ∈ _
        fin_cases i
        · exact hh _
        · rw [h₁]; exact hh _
        apply ((M.S _).smul_mem_iff (by norm_num : (-2:ℝ) ≠ 0)).mp
        rw [← h₂]
        exact hh _
      intro v hv he
      obtain ⟨h₁,h₂⟩ := pair v hv
      change v 0 = 0 at he
      funext i
      fin_cases i
      · exact he
      · exact h₁.symm.trans he
      exact h₂.trans (by rw [he,smul_zero];rfl)
    let u : Vec M.s →ₗ[ℝ] (Sensor → Vec M.s) :=
      LinearMap.pi ![LinearMap.id,LinearMap.id,(-2:ℝ) • LinearMap.id]
    refine dim_congr u ?_ (fun x _ he => congrFun he 0)
    intro x hx
    have hv := (M.mem_P₀_perm σ _).mp hx
    refine ⟨(M.mem_rel _ _).mpr ⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact hv _
      · exact hv _
      exact (M.S _).smul_mem (-2:ℝ) (hv _)
    · change x + x + (-2:ℝ) • x = 0
      module
    change (1/2:ℝ) • (x - x) = 0
    rw [sub_self,smul_zero]
  rw [← hk]
  exact dim_map_ker (M.privateRelations σ) f

theorem star_rank : M.mStar σ + M.relDim σ = finrank ℝ (M.altFiber σ) + M.τ := by
  have h := dim_quot_map (M.altFiber σ) (M.halfDifference σ)
  rw [inf_eq_right.mpr (M.half_le σ)] at h
  change M.mStar σ + _ = _ at h
  rw [← M.half_rank σ,← add_assoc,h]

theorem j_le_m : M.jStar σ ≤ M.mStar σ := by
  apply dim_restr_le
  rw [Submodule.ker_mkQ]
  exact M.half_span σ

end ThreeSensors.Model

end
