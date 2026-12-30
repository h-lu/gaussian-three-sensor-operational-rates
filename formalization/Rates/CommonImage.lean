module

public import Rates.CostBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


open Dimension

/-- Pull back the common image of the three local spaces. We allow a
completion in the entire third local space throughout. -/
def commonImage : M.Space := ⨅ i, M.T ⊔ M.U i
def small (i : Sensor) := M.U i ⊓ M.commonImage

theorem small_le : M.small ≤ M.U := fun _ => inf_le_left
theorem T_common : M.T ≤ M.commonImage := le_iInf fun _ => le_sup_left
theorem common_le_at (i : Sensor) : M.commonImage ≤ M.T ⊔ M.U i := iInf_le _ _

theorem common_eq (x : M.EquationSpace) :
    x ∈ M.commonImage ↔ ∀ i, x ∈ M.T ⊔ M.U i := Submodule.mem_iInf _

theorem common_complete (i : Sensor) : M.commonImage = M.T ⊔ M.small i := by
  refine le_antisymm ?_ (sup_le M.T_common inf_le_right)
  rw [small,← sup_inf_assoc_of_le _ M.T_common]
  exact le_inf (M.common_le_at i) le_rfl

theorem small_inf (i j : Sensor) : M.small i ⊓ M.small j = M.U i ⊓ M.U j ⊓ M.commonImage := by
  rw [small,small,inf_inf_inf_comm,inf_idem]

theorem small_shared : M.shared M.small = M.C₀ := by
  rw [M.shared_eq _ Order3.base,M.C₀_eq Order3.base]
  refine le_antisymm (inf_le_inf (inf_le_inf inf_le_left inf_le_left) inf_le_left) ?_
  rintro x ⟨⟨hx,hy⟩,hz⟩
  have he : x ∈ M.commonImage := by
    refine (M.common_eq x).mpr fun i => Submodule.mem_sup_right ?_
    fin_cases i <;> assumption
  exact ⟨⟨⟨hx,he⟩,hy,he⟩,hz,he⟩

theorem small_edges : M.edgeSum M.small = M.H ⊓ M.commonImage := by
  rw [M.edgeSum_eq M.small Order3.base,M.H_eq Order3.base]
  simp only [M.small_inf]
  refine le_antisymm (sup_le (sup_le (inf_le_inf_right _ (le_sup_left.trans le_sup_left))
    (inf_le_inf_right _ (le_sup_right.trans le_sup_left))) (inf_le_inf_right _ le_sup_right)) ?_
  rintro x ⟨hx,hp⟩
  obtain ⟨v,hv,c,⟨hc,hc'⟩,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,⟨ha,ha'⟩,b,⟨hb,hb'⟩,rfl⟩ := Submodule.mem_sup.mp hv
  have hp₀ := M.common_le_at 0 hp
  have hp₁ := M.common_le_at 1 hp
  have hp₂ := M.common_le_at 2 hp
  have h₀ : c ∈ M.T ⊔ M.U 0 := by
    simpa using (M.T ⊔ M.U 0).sub_mem hp₀ (Submodule.mem_sup_right ((M.U 0).add_mem ha hb))
  have h₁ : b ∈ M.T ⊔ M.U 1 := by
    simpa using (M.T ⊔ M.U 1).sub_mem
      ((M.T ⊔ M.U 1).sub_mem hp₁ (Submodule.mem_sup_right hc)) (Submodule.mem_sup_right ha')
  have h₂ : a ∈ M.T ⊔ M.U 2 := by
    simpa using (M.T ⊔ M.U 2).sub_mem
      ((M.T ⊔ M.U 2).sub_mem hp₂ (Submodule.mem_sup_right hc')) (Submodule.mem_sup_right hb')
  refine Submodule.mem_sup.mpr ⟨a+b,Submodule.mem_sup.mpr
    ⟨a,⟨⟨ha,ha'⟩,?_⟩,b,⟨⟨hb,hb'⟩,?_⟩,rfl⟩,c,⟨⟨hc,hc'⟩,?_⟩,rfl⟩
  · refine (M.common_eq a).mpr fun i => ?_
    fin_cases i
    · exact Submodule.mem_sup_right ha
    · exact Submodule.mem_sup_right ha'
    · exact h₂
  · refine (M.common_eq b).mpr fun i => ?_
    fin_cases i
    · exact Submodule.mem_sup_right hb
    · exact h₁
    · exact Submodule.mem_sup_right hb'
  · refine (M.common_eq c).mpr fun i => ?_
    fin_cases i
    · exact h₀
    · exact Submodule.mem_sup_right hc
    · exact Submodule.mem_sup_right hc'

theorem small_node (i : Sensor) : M.node M.small i = M.Hi i ⊓ M.commonImage := by
  rw [node,M.small_edges,small,inf_inf_inf_comm,inf_idem];rfl

theorem rd_small (V : M.Space) : M.rd (V ⊓ M.commonImage) =
    M.rd V - (dimR V - dimR (V ⊓ M.commonImage)) := by
  rw [M.rd_eq,M.rd_eq,inf_left_comm,inf_eq_left.mpr M.T_common,inf_comm V M.T]
  ring

theorem small_rank (i j : Sensor) : M.rd (M.small i ⊓ M.small j) = M.qij i j -
    (dimR (M.U i ⊓ M.U j) - dimR (M.small i ⊓ M.small j)) := by
  rw [M.small_inf,M.rd_small];rfl

end ThreeSensors.Model

end
