module

public import Rates.Retract

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor

variable {M : Model} {q : ℚ} {r : ℕ} (C : M.CycleFactor q r)


variable (k : Fin r)
def axis : ℝ →ₗ[ℝ] Vec M.s := C.embed.comp (LinearMap.single ℝ (fun _ : Fin r => ℝ) k)
def component : Vec M.s →ₗ[ℝ] ℝ := (LinearMap.proj k).comp C.proj

@[simp] theorem axis_eval (x : ℝ) : C.axis k x = C.embed (Pi.single k x) := rfl
@[simp] theorem component_eval (x) : C.component k x = C.proj x k := rfl

theorem section_id (x) : C.component k (C.axis k x) = x := by simp [C.retract]
theorem axis_in (x) : C.axis k x ∈ M.Z 1 q := C.inside _
theorem component_surj : Function.Surjective (C.component k) := fun x => ⟨_,C.section_id k x⟩

abbrev restDim := finrank ℝ (C.component k).ker
theorem dim_eq : C.restDim k + 1 = M.s := by
  have hh := (C.component k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (C.component_surj k),finrank_vec,dim_top,Module.finrank_self,
    add_comm] at hh
  exact hh

def cleaned : Vec M.s →ₗ[ℝ] Vec M.s := LinearMap.id - (C.axis k).comp (C.component k)
theorem cleaned_eq (x) : C.cleaned k x = x - C.axis k (C.component k x) := rfl
theorem cleaned_mem (x) : C.cleaned k x ∈ (C.component k).ker := by
  rw [LinearMap.mem_ker,C.cleaned_eq,map_sub,C.section_id,sub_self]

def restoreEquiv : (C.component k).ker ≃ₗ[ℝ] Vec (C.restDim k) :=
  LinearEquiv.ofFinrankEq _ _ (finrank_vec _).symm
def restore : Vec (C.restDim k) →ₗ[ℝ] Vec M.s :=
  (C.component k).ker.subtype.comp (C.restoreEquiv k).symm.toLinearMap
def erase : Vec M.s →ₗ[ℝ] Vec (C.restDim k) :=
  (C.restoreEquiv k).toLinearMap.comp ((C.cleaned k).codRestrict _ (C.cleaned_mem k))

theorem restore_zero (x) : C.component k (C.restore k x) = 0 := ((C.restoreEquiv k).symm x).property
theorem restore_inj : Function.Injective (C.restore k) :=
  Subtype.val_injective.comp (C.restoreEquiv k).symm.injective

theorem restore_erase (x) : C.restore k (C.erase k x) = x - C.axis k (C.component k x) := by
  simp only [restore,erase,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem erase_restore (x) : C.erase k (C.restore k x) = x := by
  apply C.restore_inj k
  rw [C.restore_erase,C.restore_zero,map_zero,sub_zero]

theorem erase_axis (x) : C.erase k (C.axis k x) = 0 := by
  apply C.restore_inj k
  rw [C.restore_erase,C.section_id,sub_self,map_zero]

theorem recover (x) :
    C.restore k (C.erase k x) + C.axis k (C.component k x) = x := by
  rw [C.restore_erase,sub_add_cancel]

abbrev residual : Model where
  m := M.m
  X := M.X
  s := C.restDim k
  F := (C.erase k).comp M.F
  μ := M.μ

theorem residual_valid (hm : M.Valid) : (C.residual k).Valid := by
  refine ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,?_⟩
  intro x
  obtain ⟨y,hy⟩ := hm.2.2.2.2.2 (C.restore k x)
  exact ⟨y,(congrArg (C.erase k) hy).trans (C.erase_restore k x)⟩

theorem residual_K {x y} (h : (x,y) ∈ M.K 1) :
    (C.erase k x,C.erase k y) ∈ (C.residual k).K 1 := by
  obtain ⟨u,v,ha,hb,he,hu,hv⟩ := (M.mem_K 1 _ _).mp h
  exact ((C.residual k).mem_K 1 _ _).mpr
    ⟨u,v,ha,hb,he,congrArg (C.erase k) hu,congrArg (C.erase k) hv⟩

theorem restore_K {x y} (h : (x,y) ∈ (C.residual k).K 1) :
    (C.restore k x,C.restore k y) ∈ M.K 1 := by
  obtain ⟨u,v,ha,hb,he,rfl,rfl⟩ := ((C.residual k).mem_K 1 _ _).mp h
  have h₀ : (M.F u,M.F v) ∈ M.K 1 := (M.mem_K 1 _ _).mpr ⟨u,v,ha,hb,he,rfl,rfl⟩
  have h₁ : C.component k (M.F v) = (q:ℝ) • C.component k (M.F u) :=
    congrFun (C.maps h₀) k
  change (C.restore k (C.erase k (M.F u)),C.restore k (C.erase k (M.F v))) ∈ _
  rw [C.restore_erase,C.restore_erase,h₁,map_smul]
  exact (M.K 1).sub_mem h₀ ((M.mem_Z_one _ _).mp (C.axis_in k _))

theorem restore_Z {s t : ℝ} {x} (h : x ∈ (C.residual k).Z s t) :
    C.restore k x ∈ M.Z s t := by
  rw [M.mem_Z,← map_smul,← map_smul]
  exact C.restore_K k (((C.residual k).mem_Z _ _ _).mp h)

theorem erase_Z {s t : ℝ} {x} (h : x ∈ M.Z s t) :
    C.erase k x ∈ (C.residual k).Z s t := by
  rw [(C.residual k).mem_Z,← map_smul,← map_smul]
  exact C.residual_K k ((M.mem_Z _ _ _).mp h)

end ThreeSensors.Model.CycleFactor

end
