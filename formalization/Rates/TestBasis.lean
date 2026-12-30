module

public import Rates.HarmonicBasis

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

variable (σ : Equiv.Perm Sensor)


abbrev remStar := M.mStar σ - M.jStar σ

structure TestBasis (M : Model) (σ : Equiv.Perm Sensor) where
  B : Coords (M.mStar σ) →ₗ[ℝ] Vec M.s
  Bmem : ∀ x, B x ∈ M.altFiber σ
  privateKer : ∀ x, B x ∈ M.halfDifference σ → x = 0
  tail : Coords (M.mStar σ) →ₗ[ℝ] Coords (M.remStar σ)
  tailKer : ∀ x, B x ∈ M.privateSpan σ → tail x = 0 → x = 0
  L : Coords (M.mStar σ) →ₗ[ℝ] M.X
  R : Coords (M.mStar σ) →ₗ[ℝ] M.X
  privateLift : ∀ i, Coords (M.mulDim σ i) →ₗ[ℝ] M.X
  Lzero : ∀ x, M.reading (σ 1) (L x) = 0
  Rzero : ∀ x, M.reading (σ 0) (R x) = 0
  third : ∀ x, M.reading (σ 2) (L x) = M.reading (σ 2) (R x)
  FL : ∀ x, M.F (L x) = B x
  FR : ∀ x, M.F (R x) = -B x
  localZero : ∀ i j, j ≠ i → ∀ x, M.reading (σ j) (privateLift i x) = 0
  localMem : ∀ i x, M.F (privateLift i x) ∈ M.piece σ i
  localInj : ∀ i, Function.Injective (M.F.comp (privateLift i))

theorem basis_exists : Nonempty (M.TestBasis σ) := by
  obtain ⟨B,hB,hk,he⟩ := M.cycle_section σ
  obtain ⟨L,R,hL,hR,ht,he₁,he₂⟩ := M.lift_alt σ B hB
  choose p hp hm hi using M.piece_section σ
  let P := ((off (M.privateSpan σ)).comp B).ker
  let e : P ≃ₗ[ℝ] Coords (M.remStar σ) :=
    LinearEquiv.ofFinrankEq _ _ (he.trans (finrank_coords _).symm)
  obtain ⟨v,hv⟩ := e.toLinearMap.exists_extend
  refine ⟨⟨B,hB,hk,v,?_,L,R,p,hL,hR,ht,he₁,he₂,hp,hm,hi⟩⟩
  intro x hx h
  have hx' : x ∈ P := by unfold P;rw [LinearMap.ker_comp,ker_off];exact hx
  have he' : e ⟨x,hx'⟩ = 0 := (DFunLike.congr_fun hv (⟨x,hx'⟩ : P)).symm.trans h
  exact congrArg Subtype.val (e.injective (he'.trans (map_zero _).symm))

namespace TestBasis
variable {M σ} (T : M.TestBasis σ)

abbrev localMap (i) := M.F.comp (T.privateLift i)
abbrev LocalVec (M : Model) (σ : Equiv.Perm Sensor) :=
  ∀ i, Coords (M.mulDim σ i)
abbrev Param (M : Model) (σ : Equiv.Perm Sensor) :=
  Coords (M.mStar σ) × LocalVec M σ

def U : LocalVec M σ →ₗ[ℝ] Vec M.s :=
  ∑ i, (T.localMap i).comp (LinearMap.proj i)

theorem U_eq (u) :
    T.U u = T.localMap 0 (u 0) + T.localMap 1 (u 1) + T.localMap 2 (u 2) := by
  simp only [U,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply]

theorem U_mem (u) : T.U u ∈ M.privateSpan σ :=
  (M.mem_span σ _).mpr ⟨fun i => T.localMap i (u i),fun i => T.localMem i _,(T.U_eq u).symm⟩

theorem cross_zero (z) (u : LocalVec M σ) (hu : T.U u = 0)
    (he : (2:ℝ) • T.B z + T.localMap 0 (u 0) - T.localMap 1 (u 1) = 0) : z = 0 := by
  have h : (fun i => T.localMap i (u i)) ∈ M.privateRelations σ :=
    (M.mem_rel σ _).mpr ⟨fun i => M.piece_le σ i (T.localMem _ _),(T.U_eq _).symm.trans hu⟩
  apply T.privateKer
  apply neg_mem_iff.mp
  refine (M.half_mem σ _).mpr ⟨_,h,?_⟩
  have hh : T.localMap 0 (u 0) - T.localMap 1 (u 1) = -((2:ℝ) • T.B z) :=
    eq_neg_of_add_eq_zero_right (by rw [← add_sub_assoc];exact he)
  rw [hh]
  module

end TestBasis

end ThreeSensors.Model

end
