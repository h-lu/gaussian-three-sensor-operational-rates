module

public import Rates.HarmonicOrder
public import Rates.HighFinite

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor

variable {M : Model} {q : ℚ} {r : ℕ} (C : M.CycleFactor q r)


open Projection

structure Channels where
  σ : Equiv.Perm Sensor
  f : ∀ i, Vec (M.m i) →ₗ[ℝ] Coords r
  sum : ∀ x, f (σ 0) (M.reading (σ 0) x) + f (σ 1) (M.reading (σ 1) x) =
    f (σ 2) (M.reading (σ 2) x)
  diff : ∀ x, C.proj (M.F x) = f (σ 0) (M.reading (σ 0) x) - f (σ 1) (M.reading (σ 1) x)
  L : Coords r →ₗ[ℝ] M.X
  R : Coords r →ₗ[ℝ] M.X
  noL : ∀ x, M.reading (σ 1) (L x) = 0
  noR : ∀ x, M.reading (σ 0) (R x) = 0
  joint : ∀ x, M.reading (σ 2) (L x) = M.reading (σ 2) (R x)
  left : ∀ x, M.F (L x) = C.embed x
  right : ∀ x, M.F (R x) = -C.embed x

theorem channels (h : M.Exception q) (hq : harmonic q) : Nonempty C.Channels := by
  obtain ⟨a,ha,he⟩ := C.local_read h
  obtain ⟨L,R,hl,hr,hj,h₁,h₂⟩ := M.lift_alt (harmonicOrder q) C.embed
    (fun x => by rw [M.harmonic_fiber hq];exact C.inside x)
  rcases hq with rfl|rfl|rfl
  · refine ⟨⟨harmonicOrder _,a,?_,?_,L,R,hl,hr,hj,h₁,h₂⟩⟩
    · rw [show harmonicOrder (-1) = 1 by norm_num [harmonicOrder]]
      exact ha
    intro x
    rw [he,show harmonicOrder (-1) = 1 by norm_num [harmonicOrder],
      Rat.cast_neg,Rat.cast_one,neg_one_smul,sub_eq_add_neg]
    rfl
  · let v := fun i : Sensor => (if i = 0 then -(1/2) else 1/2 : ℝ) • a i
    have e₀ : harmonicOrder (1/2) 0 = 2 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
    have e₁ : harmonicOrder (1/2) 1 = 0 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
    have e₂ : harmonicOrder (1/2) 2 = 1 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
    refine ⟨⟨harmonicOrder _,v,?_,?_,L,R,hl,hr,hj,h₁,h₂⟩⟩
    · intro x
      rw [e₀,e₁,e₂]
      simp only [v,LinearMap.smul_apply,show (2:Sensor) ≠ 0 by decide,show (1:Sensor) ≠ 0 by decide,
        ite_false,ite_true,← ha]
      module
    intro x
    rw [he,e₀,e₁]
    simp only [v,LinearMap.smul_apply,show (2:Sensor) ≠ 0 by decide,ite_false,ite_true,← ha,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    module
  let v := fun i : Sensor => (if i = 1 then -1 else 1 : ℝ) • a i
  have e₀ : harmonicOrder 2 0 = 2 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
  have e₁ : harmonicOrder 2 1 = 1 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
  have e₂ : harmonicOrder 2 2 = 0 := by norm_num [harmonicOrder,Equiv.swap_apply_def]
  refine ⟨⟨harmonicOrder _,v,?_,?_,L,R,hl,hr,hj,h₁,h₂⟩⟩
  · intro x
    rw [e₀,e₁,e₂]
    simp only [v,LinearMap.smul_apply,show (2:Sensor) ≠ 1 by decide,show (0:Sensor) ≠ 1 by decide,
      ite_false,ite_true,← ha]
    module
  intro x
  rw [he,e₀,e₁]
  simp only [v,LinearMap.smul_apply,show (2:Sensor) ≠ 1 by decide,ite_false,ite_true,← ha,
    Rat.cast_ofNat]
  module

namespace Channels
variable {C} (U : C.Channels)

def coord (i : Sensor) := (U.f i).comp (M.reading i)
def input (x : M.X) : Projection.Point (Coords r) :=
  ((U.coord (U.σ 0) x,U.coord (U.σ 1) x),U.coord (U.σ 2) x)
theorem support (x) : (U.input x).1.1 + (U.input x).1.2 = (U.input x).2 := U.sum x
theorem observed (x) : C.proj (M.F x) = demand (U.input x) := U.diff x

end Channels

end ThreeSensors.Model.CycleFactor

end
