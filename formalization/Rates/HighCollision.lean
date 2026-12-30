module

public import Rates.HighMoment
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Bertrand

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


def flag (p : Prop) : ℝ := if p then 1 else 0
theorem flag_nn (p) : 0 ≤ flag p := by unfold flag;split <;> norm_num
theorem flag_le (p) : flag p ≤ 1 := by unfold flag;split <;> norm_num
theorem flag_or (p q) : flag (p ∨ q) ≤ flag p + flag q := by
  by_cases hp : p
  · simp [flag,hp];split <;> norm_num
  simp [flag,hp]

theorem flag_sum {A : Type} [Fintype A] (g : A → Prop) :
    ∑ x, flag (g x) = (Finset.univ.filter g).card := by
  simp [flag]

variable {I K G A : Type} [Fintype I] [Field K] [AddCommGroup G] [Module K G]

def project (U : I → G) (v : I → K) := ∑ i, v i • U i

theorem project_add (U : I → G) (v w : I → K) :
    project U (v+w) = project U v + project U w := by
  simp [project,add_smul,Finset.sum_add_distrib]
theorem project_sub (U : I → G) (v w : I → K) :
    project U (v-w) = project U v - project U w := by
  simp [project,sub_smul,Finset.sum_sub_distrib]
theorem project_one (U : I → G) (v : I → K) [DecidableEq I] (i : I) (u : G) :
    project (U + Pi.single i u) v = project U v + v i • u := by
  simp only [project,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  rw [Fintype.sum_eq_single i (f:=fun j => v j • (Pi.single i u : I → G) j)]
  · rw [Pi.single_eq_same]
  intro j hj
  rw [Pi.single_eq_of_ne hj,smul_zero]

variable [Fintype G]
theorem sparse {J : Type} [Fintype J] [AddCommGroup J]
    (u : G → J) (p : J → Prop)
    (hp : ∀ j x y, p (j+u x) → p (j+u y) → x = y) :
    avg (fun j => flag (p j)) ≤ 1/(Fintype.card G:ℝ) := by
  let f := fun j => flag (p j)
  have he (x : G) : avg f = avg (fun j => f (j+u x)) :=
    (avg_equiv (Equiv.addRight (u x)) (fun j => f (j+u x)) f (fun _ => rfl)).symm
  have he' : avg f = avg (fun x => avg (fun j => f (j+u x))) :=
    (avg_const (I:=G) (avg f)).symm.trans (avg_congr he)
  change avg f ≤ _
  rw [he',avg_comm (fun x j => f (j+u x))]
  apply avg_le
  intro j
  unfold f avg
  rw [flag_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht : (Finset.univ.filter fun x : G => p (j + u x)).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      hp j x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  exact_mod_cast ht

theorem collision {v w : I → K} (h : v ≠ w) :
    avg (fun U : I → G => flag (project U v = project U w)) ≤ 1/(Fintype.card G:ℝ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine sparse (fun u : G => (Pi.single i u : I → G))
    (fun U => project U v = project U w) ?_
  intro U x y hx hy
  have hl (u : G) (h : project (U + Pi.single i u) v = project (U + Pi.single i u) w) :
      (v i - w i) • u = project U w - project U v := by
    rw [project_one,project_one] at h
    rw [sub_smul,sub_eq_sub_iff_add_eq_add]
    rw [add_comm (v i • u)]
    exact h
  exact smul_right_injective G (sub_ne_zero.mpr hi) ((hl x hx).trans (hl y hy).symm)

theorem cast_close {p : ℕ} {x y : ℤ} (h : (x : ZMod p) = (y : ZMod p))
    (h₁ : x-y < p) (h₂ : y-x < p) : x = y := by
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

def reduce (p : ℕ) (v : A → ℤ) (x : I → A) (i : I) := (v (x i) : ZMod p)

omit [Fintype I] in
theorem reduce_inj {p : ℕ} {v : A → ℤ} (hv : Function.Injective v)
    (hb : ∀ a b, v a - v b < p) : Function.Injective (reduce (I:=I) p v) := by
  intro x y h
  exact funext fun i => hv (cast_close (p:=p) (congrFun h i) (hb _ _) (hb _ _))

omit [Fintype I] in
theorem reduceS {p : ℕ} (h : 128 < p) :
    Function.Injective (reduce (I:=I) p symVal) :=
  reduce_inj side_inj fun a b => by have := side_range a; have := side_range b;omega

omit [Fintype I] in
theorem reduceT {p : ℕ} (h : 2 < p) :
    Function.Injective (reduce (I:=I) p sumVal) :=
  reduce_inj target_inj fun a b => by have := target_range a; have := target_range b;omega

end ThreeSensors.Projection

end
