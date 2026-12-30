module

public import Rates.AllLabels

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis


variable {M : Model} {σ : Equiv.Perm Sensor} (T : M.TestBasis σ)


open Cross FD Real
abbrev Piece (M : Model) (σ : Equiv.Perm Sensor) (l : ℕ) (i : Sensor) :=
  BoxPoint (M.mulDim σ i) l

abbrev SideAt (M : Model) (σ : Equiv.Perm Sensor) (l : ℕ) (i : Sensor) :=
  Axis (M.mStar σ) l (Piece M σ l i)

abbrev Index (M : Model) (σ : Equiv.Perm Sensor) (l : ℕ) :=
  Point (SideAt M σ l 0) (SideAt M σ l 1) (Piece M σ l 2)

variable {l : ℕ}

def locals (p : Index M σ l) : LocalVec M σ :=
  Fin.cons (num p.1.1.2) (Fin.cons (num p.1.2.2) (Fin.cons (num p.2) (fun j => Fin.elim0 j)))

def diff (p : Index M σ l) := val p.1.1 - val p.1.2

def lift : LocalVec M σ →ₗ[ℝ] M.X := ∑ i, (T.privateLift i).comp (LinearMap.proj i)
def stim (p : Index M σ l) :=
  T.L (val p.1.1) + T.R (val p.1.2) + T.lift (locals p)

theorem lift_eq (p : Index M σ l) : T.lift (locals p) =
    T.privateLift 0 (num p.1.1.2) + T.privateLift 1 (num p.1.2.2) + T.privateLift 2 (num p.2) := by
  rw [lift,Fin.sum_univ_three]; rfl

theorem stim_eq (p : Index M σ l) : M.F (T.stim p) =
    T.B (diff p) + T.U (locals p) := by
  rw [stim,map_add,map_add,T.FL,T.FR,← sub_eq_add_neg,diff,map_sub,T.lift_eq,
    map_add,map_add,T.U_eq]
  rfl

theorem locals_le (p : Index M σ l) : ‖locals p‖ ≤ 2^l := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact num_le p.1.1.2
  · exact num_le p.1.2.2
  exact num_le p.2

theorem stim_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ l, ∀ p : Index M σ l, ‖T.stim p‖ ≤ K * 2^l := by
  obtain ⟨a,ha,ha'⟩ := upper_linear T.L
  obtain ⟨b,hb,hb'⟩ := upper_linear T.R
  obtain ⟨c,hc,hc'⟩ := upper_linear T.lift
  refine ⟨a+b+c,by positivity,fun l p => ?_⟩
  rw [stim,add_mul,add_mul]
  exact norm_add_le_of_le (norm_add_le_of_le ((ha' _).trans
    (mul_le_mul_of_nonneg_left (num_le _) ha.le)) ((hb' _).trans
    (mul_le_mul_of_nonneg_left (num_le _) hb.le))) ((hc' _).trans
    (mul_le_mul_of_nonneg_left (locals_le p) hc.le))

def shifts (n : ℕ) (p : Index M σ l) := ((2:ℝ)^n)⁻¹ • T.stim p

theorem read_left (p : Index M σ l) : M.reading (σ 0) (T.stim p) =
    M.reading (σ 0) (T.L (val p.1.1) + T.privateLift 0 (num p.1.1.2)) := by
  simp only [stim,T.lift_eq,map_add,T.Rzero,T.localZero 1 0 (by decide),
    T.localZero 2 0 (by decide),add_zero]

theorem read_right (p : Index M σ l) : M.reading (σ 1) (T.stim p) =
    M.reading (σ 1) (T.R (val p.1.2) + T.privateLift 1 (num p.1.2.2)) := by
  simp only [stim,T.lift_eq,map_add,T.Lzero,T.localZero 0 1 (by decide),
    T.localZero 2 1 (by decide),zero_add,add_zero]

theorem read_joint (p : Index M σ l) : M.reading (σ 2) (T.stim p) =
    M.reading (σ 2) (T.R (val p.1.1 + val p.1.2) + T.privateLift 2 (num p.2)) := by
  simp only [stim,T.lift_eq,map_add,T.third,T.localZero 0 2 (by decide),
    T.localZero 1 2 (by decide),zero_add]

theorem num_apart {m : ℕ} {x y : BoxPoint m l} (h : x ≠ y) : 1 ≤ ‖num x - num y‖ :=
  ((int_num x).sub (int_num y)).one (sub_ne_zero.mpr (num_inj.ne h))

theorem card_index (M : Model) (σ : Equiv.Perm Sensor) (l : ℕ) :
    log (Fintype.card (Index M σ l)) = l * log 2 *
    (2*(M.mStar σ:ℝ) + (M.mulDim σ 0 + (M.mulDim σ 1:ℝ) + M.mulDim σ 2)) := by
  simp (disch:=positivity) only [Index,Point,SideAt,Axis,Piece,Fintype.card_prod,Nat.cast_mul,
    log_mul,BoxPoint.card_log]
  ring

end ThreeSensors.Model.TestBasis

end
