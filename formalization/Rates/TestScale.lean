module

public import Rates.TestBasis

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis


variable {M : Model} {σ : Equiv.Perm Sensor} (T : M.TestBasis σ)


abbrev Height (M : Model) := finrank ℝ (Vec M.s)
def chart (M : Model) := (coordEquiv (Vec M.s)).symm.toLinearMap
theorem chart_inj (M : Model) : Function.Injective (chart M) :=
  (coordEquiv (Vec M.s)).symm.injective

def change (i : Sensor) := (T.localMap i).comp (LinearMap.proj i :
  LocalVec M σ →ₗ[ℝ] Coords (M.mulDim σ i))
def crossMap : Param M σ →ₗ[ℝ] Vec M.s :=
  ((2:ℝ) • T.B).coprod (T.change 0 - T.change 1)
def sumMap : Param M σ →ₗ[ℝ] Vec M.s := T.B.coprod T.U

structure Scale (T : M.TestBasis σ) where
  Q : Vec M.s →ₗ[ℝ] Coords (Height M)
  inj : Function.Injective Q
  extra : Coords (M.mStar σ) →ₗ[ℝ] Coords (M.remStar σ)
  single : ∀ i x, 16 * ‖x‖ ≤ ‖Q (T.localMap i x)‖
  exchange : ∀ z u, 16 * ‖z‖ ≤ max ‖Q (T.crossMap (z,u))‖ ‖Q (T.U u)‖
  infer : ∀ z u, 16 * ‖z‖ ≤ max ‖Q (T.sumMap (z,u))‖ ‖extra z‖

theorem scale_exists : Nonempty T.Scale := by
  let fst := LinearMap.fst ℝ (Coords (M.mStar σ)) (LocalVec M σ)
  let snd := LinearMap.snd ℝ (Coords (M.mStar σ)) (LocalVec M σ)
  let X := (chart M).comp T.crossMap
  let Y := ((chart M).comp T.U).comp snd
  let Z := (chart M).comp T.sumMap
  let W := T.tail.comp fst
  have hz (v) (h : chart M v = 0) : v = 0 := chart_inj M (h.trans (map_zero _).symm)
  have hx : (X.prod Y).ker ≤ fst.ker := by
    rw [LinearMap.ker_prod]
    rintro ⟨z,u⟩ ⟨h₁,h₂⟩
    exact T.cross_zero z u (hz _ h₂) (by rw [add_sub_assoc];exact hz (T.crossMap (z,u)) h₁)
  have ht : (Z.prod W).ker ≤ fst.ker := by
    rw [LinearMap.ker_prod]
    rintro ⟨z,u⟩ ⟨h₁,h₂⟩
    have he : T.B z + T.U u = 0 := hz (T.sumMap (z,u)) h₁
    apply T.tailKer z _ h₂
    rw [eq_neg_of_add_eq_zero_left he]
    exact neg_mem (T.U_mem _)
  choose c hc hc' using fun i => lower_linear ((chart M).comp (T.localMap i))
    ((chart_inj M).comp (T.localInj i))
  obtain ⟨d,hd,hd'⟩ := norm_of_ker_le hx
  obtain ⟨e,he,he'⟩ := norm_of_ker_le ht
  obtain ⟨K,hK⟩ := Finite.bddAbove_range c
  let A := 16 * (K+d+e)
  have hab (i) : c i ≤ K := hK (Set.mem_range_self _)
  have hk := (hc 0).trans_le (hab 0)
  have ha : 0 < A := by unfold A;positivity
  have scale (x y a : ℝ) (hy : 0 ≤ y) (h : a ≤ K+d+e) (h' : x ≤ a*y) :
      16*x ≤ A*y := by
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_right h hy)) (by norm_num)
  refine ⟨⟨A • chart M,?_,A • T.tail,?_,?_,?_⟩⟩
  · intro x y h
    exact chart_inj M ((smul_right_injective _ ha.ne') h)
  · intro i x
    rw [LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg ha.le]
    exact scale _ _ (c i) (norm_nonneg _) (by linarith [hab i]) (hc' i x)
  · intro z u
    rw [LinearMap.smul_apply,LinearMap.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
      ← mul_max_of_nonneg _ _ ha.le]
    exact scale _ _ d (le_max_of_le_left (norm_nonneg _)) (by linarith) (hd' (z,u))
  intro z u
  rw [LinearMap.smul_apply,LinearMap.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
    ← mul_max_of_nonneg _ _ ha.le]
  exact scale _ _ e (le_max_of_le_left (norm_nonneg _)) (by linarith) (he' (z,u))

end ThreeSensors.Model.TestBasis

end
