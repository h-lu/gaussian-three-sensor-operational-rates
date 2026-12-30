module

public import Rates.HarmonicOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

variable (σ : Equiv.Perm Sensor)


abbrev piece (i : Sensor) := (M.privateRelations σ).map (LinearMap.proj i)

theorem mem_rel (v : Sensor → Vec M.s) :
    v ∈ M.privateRelations σ ↔ (∀ i, v i ∈ M.S {σ i}) ∧ v 0 + v 1 + v 2 = 0 := by
  simp [privateRelations,Submodule.mem_iInf,Fin.sum_univ_three]

theorem piece_le (i) : M.piece σ i ≤ M.S {σ i} := by
  rintro _ ⟨v,hv,rfl⟩
  exact ((M.mem_rel σ v).mp hv).1 i

theorem piece_sub (i) : M.piece σ i ≤ M.privateSpan σ :=
  le_iSup _ i

theorem mem_span (x : Vec M.s) :
    x ∈ M.privateSpan σ ↔ ∃ v : Sensor → Vec M.s,
      (∀ i, v i ∈ M.piece σ i) ∧ v 0 + v 1 + v 2 = x := by
  constructor
  · rw [privateSpan,show (⨆ i, (M.privateRelations σ).map (LinearMap.proj i)) =
        M.piece σ 0 ⊔ M.piece σ 1 ⊔ M.piece σ 2 from by
        refine le_antisymm (iSup_le fun i => ?_)
          (sup_le (sup_le (M.piece_sub _ _) (M.piece_sub _ _)) (M.piece_sub _ _))
        fin_cases i
        · exact le_sup_left.trans le_sup_left
        · exact le_sup_right.trans le_sup_left
        exact le_sup_right]
    intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨![a,b,z],?_,rfl⟩
    intro i
    fin_cases i
    · exact ha
    · exact hb
    exact hz
  rintro ⟨v,hv,rfl⟩
  exact add_mem (add_mem (M.piece_sub _ _ (hv 0)) (M.piece_sub _ _ (hv 1)))
    (M.piece_sub _ _ (hv 2))

theorem mem_P₀_perm (x : Vec M.s) :
    x ∈ M.P₀ ↔ ∀ i, x ∈ M.S {σ i} := by
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂⟩ i
    generalize σ i = j
    fin_cases j
    · exact h₀
    · exact h₁
    exact h₂
  intro h
  have hx (i) : x ∈ M.S {i} := by obtain ⟨j,rfl⟩ := σ.surjective i; exact h _
  exact ⟨⟨hx _,hx _⟩,hx _⟩

theorem half_mem (z : Vec M.s) : z ∈ M.halfDifference σ ↔
    ∃ v ∈ M.privateRelations σ, (1/2:ℝ) • (v 0 - v 1) = z := Iff.rfl

theorem half_span : M.halfDifference σ ≤ M.privateSpan σ := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := (M.half_mem σ z).mp hz
  have hh i : v i ∈ M.privateSpan σ := M.piece_sub σ i ⟨v,hv,rfl⟩
  exact (M.privateSpan σ).smul_mem _ ((M.privateSpan σ).sub_mem (hh 0) (hh 1))

theorem half_le : M.halfDifference σ ≤ M.altFiber σ := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := (M.half_mem σ z).mp hz
  obtain ⟨h,hv⟩ := (M.mem_rel σ v).mp hv
  choose p hp he using fun i => Submodule.mem_map.mp (h i)
  have ht (i j : Sensor) (hne : i ≠ j) : M.reading (σ i) (p j) = 0 :=
    (M.mem_var_read _ _).mp (hp j) _ (by simp [hne])
  have hh : v 2 = -(v 0+v 1) := eq_neg_of_add_eq_zero_right hv
  rw [alt_mem]
  refine ⟨p 0 + (1/2:ℝ) • p 2,p 1 + (1/2:ℝ) • p 2,?_,?_,?_,?_,?_⟩
  · rw [map_add,map_smul,ht 1 0 (by decide),ht 1 2 (by decide),smul_zero,add_zero]
  · rw [map_add,map_smul,ht 0 1 (by decide),ht 0 2 (by decide),smul_zero,add_zero]
  · rw [map_add,map_add,ht 2 0 (by decide),ht 2 1 (by decide)]
  · rw [map_add,map_smul,he,he,hh];module
  rw [map_add,map_smul,he,he,hh];module

end ThreeSensors.Model

end
