module

public import Rates.Defs
public import Solution.RankSpace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

/-- An order with no constraint on its price. -/
structure Order3 (i j l : Sensor) : Prop where
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l

namespace Order3

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem swap : Order3 j i l := ⟨o.ij.symm,o.jl,o.il⟩
theorem flip : Order3 i l j := ⟨o.il,o.ij,o.jl.symm⟩
theorem rot : Order3 j l i := o.swap.flip
theorem rot' : Order3 l i j := o.flip.swap

theorem enum : (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨
    (i = 1 ∧ j = 0 ∧ l = 2) ∨ (i = 1 ∧ j = 2 ∧ l = 0) ∨
    (i = 2 ∧ j = 0 ∧ l = 1) ∨ (i = 2 ∧ j = 1 ∧ l = 0) := by
  obtain ⟨h,h',h''⟩ := o
  revert i j l
  decide

theorem cases (x : Sensor) : x = i ∨ x = j ∨ x = l := by
  obtain ⟨h,h',h''⟩ := o
  revert i j l x
  decide

theorem univ : (Finset.univ : Finset Sensor) = {i,j,l} := by
  ext x
  simpa using o.cases x

theorem sum {W : Type} [AddCommMonoid W] (f : Sensor → W) :
    ∑ t, f t = f i + f j + f l := by
  rw [o.univ,Finset.sum_insert (by simp [o.ij,o.il]),
    Finset.sum_insert (by simp [o.jl]),Finset.sum_singleton,add_assoc]

theorem perm : ∃ p : Equiv.Perm Sensor, p 0 = i ∧ p 1 = j ∧ p 2 = l := by
  let f : Sensor → Sensor := ![i,j,l]
  have hf : Function.Surjective f := by
    intro x
    rcases o.cases x with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf),rfl,rfl,rfl⟩

omit o in
theorem of_perm (p : Equiv.Perm Sensor) : Order3 (p 0) (p 1) (p 2) :=
  ⟨p.injective.ne (by decide),p.injective.ne (by decide),p.injective.ne (by decide)⟩

omit o in
theorem base : Order3 0 1 2 := of_perm 1

omit o in
theorem with_first (i : Sensor) : ∃ j l, Order3 i j l := by
  fin_cases i
  · exact ⟨_,_,base⟩
  · exact ⟨_,_,base.rot⟩
  · exact ⟨_,_,base.rot'⟩

theorem block_enum (b : Block) :
    b = Block.all ∨ b = Block.pair i j ∨ b = Block.pair i l ∨ b = Block.pair j l ∨
      b = Block.single i ∨ b = Block.single j ∨ b = Block.single l := by
  obtain ⟨h,h',h''⟩ := o
  revert i j l b
  decide +revert

end Order3

/-- Real dimension used for the saving inequalities. -/
def dimR {V : Type} [AddCommGroup V] [Module ℝ V] (A : Submodule ℝ V) : ℝ :=
  finrank ℝ A

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem dimR_nonneg (A : Submodule ℝ V) : 0 ≤ dimR A := Nat.cast_nonneg _

omit [FiniteDimensional ℝ V] in
@[simp] theorem dimR_bot : dimR (⊥ : Submodule ℝ V) = 0 := by simp [dimR]

theorem dimR_mono {A B : Submodule ℝ V} (h : A ≤ B) : dimR A ≤ dimR B :=
  Nat.cast_le.mpr (Submodule.finrank_mono h)

theorem dimR_law (A B : Submodule ℝ V) :
    dimR (A ⊔ B) + dimR (A ⊓ B) = dimR A + dimR B := by
  unfold dimR
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

theorem dimR_map {W : Type} [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W)
    (A : Submodule ℝ V) :
    dimR (A.map f) + dimR (A ⊓ f.ker) = dimR A := by
  unfold dimR
  exact_mod_cast rank_on f A

omit [FiniteDimensional ℝ V] in
theorem dimR_map_inj {W : Type} [AddCommGroup W] [Module ℝ W] {f : V →ₗ[ℝ] W}
    (hf : Function.Injective f) (A : Submodule ℝ V) : dimR (A.map f) = dimR A :=
  congrArg Nat.cast (rank_on_injective hf A)

end

end ThreeSensors

end
