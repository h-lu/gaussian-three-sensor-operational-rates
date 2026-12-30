module

public import Rates.Dim
public import Rates.Majority

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

/-- The coefficient defect of a target pair. -/
def defect (t : ℝ) : (Vec M.s × Vec M.s) →ₗ[ℝ] Vec M.s :=
  LinearMap.snd ℝ _ _ - t • LinearMap.fst ℝ _ _

@[simp] theorem defect_apply (t : ℝ) (z : Vec M.s × Vec M.s) :
    M.defect t z = z.2 - t • z.1 := rfl

theorem fst_in_C {q : ℝ} (h0 : q ≠ 0) (h1 : q ≠ 1) {z : Vec M.s × Vec M.s}
    (hz : z ∈ M.K 1) (hd : M.defect q z ∈ M.C) : z.1 ∈ M.C := by
  obtain ⟨a,b,c⟩ := M.components_K hz
  have h12 : z.2 - q • z.1 ∈ M.S {1,2} := hd.2
  have h01 : z.2 - q • z.1 ∈ M.S {0,1} := hd.1.1
  refine ⟨⟨?_,a⟩, ?_⟩
  · apply ((M.S _).smul_mem_iff (sub_ne_zero.mpr h1.symm)).mp
    rw [sub_smul, one_smul]
    convert (M.S {0,1}).add_mem c h01 using 1
    abel
  · apply ((M.S _).smul_mem_iff h0).mp
    simpa using (M.S {1,2}).sub_mem b h12

theorem vert_in_J {q : ℝ} {z : Vec M.s} (hz : (0,z) ∈ M.K 1)
    (hd : z ∈ M.Z 1 q) : z ∈ M.J := by
  rw [mem_J]
  refine ⟨?_,hz⟩
  simpa using (M.K 1).sub_mem ((M.mem_Z_one q z).mp hd) ((M.K 1).smul_mem q hz)

theorem split_ineq {q : ℚ} (h0 : (q:ℝ) ≠ 0) (h1 : (q:ℝ) ≠ 1) :
    finrank ℝ ↥(M.Z 1 q ⊓ M.differenceSpace q) + finrank ℝ (M.Z 1 q) ≤
      M.cDim + M.fDim := by
  let A := M.Z 1 q
  let d := M.defect q
  let R := M.K 1 ⊓ A.comap d
  let π := LinearMap.fst ℝ (Vec M.s) (Vec M.s)
  let ι := (LinearMap.id : Vec M.s →ₗ[ℝ] Vec M.s).prod ((q:ℝ) • LinearMap.id)
  have e : R.map d = M.Z 1 q ⊓ M.differenceSpace q := by
    rw [inf_comm, differenceSpace, Submodule.map_inf_eq_map_inf_comap]
    rfl
  have e' : finrank ℝ A ≤ finrank ℝ ↥(R ⊓ d.ker) := by
    apply dim_congr ι
    · intro x hx
      have hz : d (ι x) = 0 := sub_self _
      exact ⟨⟨(M.mem_Z_one _ x).mp hx, show d (ι x) ∈ A by rw [hz]; exact A.zero_mem⟩,hz⟩
    · exact fun x _ hx => congrArg Prod.fst hx
  have hf : R.map π ≤ M.C := by
    apply Submodule.map_le_iff_le_comap.mpr
    intro z hz
    exact M.fst_in_C h0 h1 hz.1 ((M.Z_le_C one_ne_zero h0 h1.symm) hz.2)
  have hv : finrank ℝ ↥(R ⊓ π.ker) ≤ M.fDim := by
    apply dim_congr (LinearMap.snd ℝ _ _)
    · rintro ⟨x,y⟩ ⟨⟨hz,hd⟩,he⟩
      change x = 0 at he
      subst x
      change y - (q:ℝ) • (0 : Vec M.s) ∈ A at hd
      rw [smul_zero,sub_zero] at hd
      exact M.vert_in_J hz hd
    · exact fun z hz he => Prod.ext hz.2 he
  have h₁ := dim_map_ker R d
  rw [e] at h₁
  have h₂ := dim_map_ker R π
  have h₃ : finrank ℝ (R.map π) ≤ M.cDim := Submodule.finrank_mono hf
  change finrank ℝ (M.Z 1 q) ≤ _ at e'
  omega

theorem splitRank_eq (q : ℚ) :
    M.splitRank q = finrank ℝ ((M.Z 1 q).map (M.differenceSpace q).mkQ) := by
  unfold splitRank
  have := dim_quot_map (M.Z 1 q) (M.differenceSpace q)
  omega

theorem Exception.gap_le_split {M : Model} {q : ℚ} (h : M.Exception q) :
    2 * M.μAt 1 q - (M.cDim + M.fDim) ≤ M.splitRank q := by
  rw [h.mu, splitRank]
  have := M.split_ineq (q:=q) h.nonzero h.nonunit
  omega

end ThreeSensors.Model

end
