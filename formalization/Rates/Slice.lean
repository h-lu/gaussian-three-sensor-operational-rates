module

public import Rates.Directions

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

theorem coordZ_eq (i : Sensor) :
    M.coordZ i = M.Z (Dir.axis i).fst (Dir.axis i).snd := by fin_cases i <;> rfl

theorem coord_slice (i : Sensor) :
    M.C ⊓ M.coordZ i = M.pull (M.H ⊔ M.E (.axis i)) := by
  rw [M.coordZ_pull,M.C_pull, ← M.pull_inf, M.E_axis, Ni,
    ← inf_sup_assoc_of_le (M.U i) M.H_le_Nplus,inf_comm M.Nplus,sup_comm M.H]

theorem E_fiber (ξ : Dir) : M.pull (M.E ξ) ≤ M.Z ξ.fst ξ.snd := by
  intro z hz
  obtain ⟨a,ha,b,hb,hc,he⟩ := (M.mem_E ξ (M.B z)).mp hz
  rw [mem_Z,K_graph,map_smul,map_smul,← he]
  refine ⟨_,(M.U 2).smul_mem (ξ.fst*ξ.snd) hc,?_,?_⟩
  · convert (M.U 0).smul_mem (ξ.fst*(ξ.fst-ξ.snd)) ha using 1
    module
  · convert (M.U 1).smul_mem (ξ.snd*(ξ.snd-ξ.fst)) hb using 1
    module

theorem H_le_E {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    M.H ≤ M.E (.affine t) := by
  rw [M.H_eq Order3.base]
  refine sup_le (sup_le ?_ ?_) ?_
  · intro x hx
    apply ((M.E (.affine t)).smul_mem_iff (sub_ne_zero.mpr h1.symm)).mp
    exact (M.mem_E _ _).mpr ⟨x,hx.1,-x,(M.U 1).neg_mem hx.2,by simp,
      by simp [sub_smul]; module⟩
  · intro x hx
    exact (M.mem_E _ _).mpr ⟨x,hx.1,0,(M.U 1).zero_mem,
      by rw [add_zero]; exact hx.2,by simp⟩
  · intro x hx
    apply ((M.E (.affine t)).smul_mem_iff h0).mp
    exact (M.mem_E _ _).mpr ⟨0,(M.U 0).zero_mem,x,hx.1,
      by rw [zero_add];exact hx.2,by simp⟩

theorem Z_noncoord_pull {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    M.Z 1 t = M.pull (M.E (.affine t)) := by
  refine le_antisymm ?_ (M.E_fiber (.affine t))
  intro z hz
  rw [M.mem_Z_one,M.K_graph,map_smul] at hz
  obtain ⟨w,hw,hx,hy⟩ := hz
  apply ((M.E (.affine t)).smul_mem_iff (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))).mp
  apply (M.mem_E _ _).mpr
  refine ⟨_,(M.U 0).smul_mem t hx,_,(M.U 1).neg_mem hy,?_,?_⟩
  · convert (M.U 2).smul_mem (1-t) hw using 1
    module
  · rw [Dir.fst_affine,Dir.snd_affine]
    module

theorem slice_eq (ξ : Dir) :
    M.C ⊓ M.Z ξ.fst ξ.snd = M.pull (M.H ⊔ M.E ξ) := by
  cases ξ with
  | vert => exact M.coord_slice 1
  | affine t =>
    by_cases h0 : t = 0
    · subst t; exact M.coord_slice 0
    by_cases h1 : t = 1
    · subst t; exact M.coord_slice 2
    change t ≠ 1 at h1
    rw [Dir.fst_affine,Dir.snd_affine,inf_eq_right.mpr
      (M.Z_le_C one_ne_zero h0 h1.symm),sup_eq_right.mpr (M.H_le_E h0 h1)]
    exact M.Z_noncoord_pull h0 h1

theorem kernel_axis (p : M.stars) (h : p.val.1 ∈ M.H) : p.val.2 ∈ M.H := by
  have hx : p.val.1 ∈ M.Hi 0 := ⟨p.2.1,h⟩
  rw [M.Hi_eq Order3.base] at hx
  obtain ⟨a,⟨ha,hb⟩,c,⟨hc,hd⟩,he⟩ := Submodule.mem_sup.mp hx
  have hy : p.val.2 + a ∈ M.U 1 ⊓ M.U 2 := by
    refine ⟨(M.U 1).add_mem p.2.2.1 hb,?_⟩
    have hf : p.val.2 + a = p.val.1 + p.val.2 - c := by rw [← he]; abel
    rw [hf]
    exact (M.U 2).sub_mem p.2.2.2 hd
  rw [M.H_eq Order3.base]
  exact Submodule.mem_sup.mpr ⟨-a,Submodule.mem_sup_left
    (show -a ∈ M.U 0 ⊓ M.U 1 from ⟨(M.U 0).neg_mem ha,(M.U 1).neg_mem hb⟩),_,hy,by abel⟩

theorem kernel_axis' (p : M.stars) (h : p.val.2 ∈ M.H) : p.val.1 ∈ M.H := by
  have hy : p.val.2 ∈ M.Hi 1 := ⟨p.2.2.1,h⟩
  rw [M.Hi_eq Order3.base.swap] at hy
  obtain ⟨b,⟨ha,hb⟩,c,⟨hc,hd⟩,he⟩ := Submodule.mem_sup.mp hy
  have hx : p.val.1 + b ∈ M.U 0 ⊓ M.U 2 := by
    refine ⟨(M.U 0).add_mem p.2.1 hb,?_⟩
    have hf : p.val.1 + b = p.val.1 + p.val.2 - c := by rw [← he]; abel
    rw [hf]
    exact (M.U 2).sub_mem p.2.2.2 hd
  rw [M.H_eq Order3.base.swap]
  exact Submodule.mem_sup.mpr ⟨-b,Submodule.mem_sup_left
    (show -b ∈ M.U 1 ⊓ M.U 0 from ⟨(M.U 1).neg_mem ha,(M.U 0).neg_mem hb⟩),_,hx,by abel⟩

end ThreeSensors.Model

end
