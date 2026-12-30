module

public import Rates.ArrayTypes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets

def bits (m b : ℕ) (f : Kind → ℝ) (ν : Kind) : ℕ := ⌊f ν * b / m⌋₊
def lim (k : Kind → ℕ) (ν : Kind) : ℕ := 3 * 2 ^ k ν
theorem lim_pos (k : Kind → ℕ) (ν : Kind) : 0 < lim k ν := by unfold lim; positivity

def power (f : Kind → ℝ) (s : Shape) : ℝ := ∑ ν, f ν * (tag s ν).rk
def levels (f : Kind → ℝ) (s : Shape) := ⌈power f s⌉₊

def weight (z : Block → ℝ) (u : ℝ) : Kind → ℝ
  | none => u
  | some S => z S

theorem weight_nonneg {z : Block → ℝ} {u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) :
    0 ≤ weight z u := by
  rintro (_|S)
  · exact hu
  · exact hz S

theorem power_eq (z : Block → ℝ) (u : ℝ) (s : Shape) :
    power (weight z u) s = u * s.2.rk + ∑ S ∈ s.1, z S := by
  rw [power,Fintype.sum_option]
  refine congrArg (u * s.2.rk + ·) ?_
  rw [← Finset.sum_filter_of_ne (s:=Finset.univ) (p:=fun S => S ∈ s.1)
    (by intro S _ h; by_contra he; simp [tag,he,Mode.rk] at h)]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_congr rfl fun S h => by simp [weight,tag,h,Mode.rk]

theorem bits_prop {f : Kind → ℝ} (hf : 0 ≤ f) {m : ℕ} (hm : 0 < m) (b : ℕ) (ν : Kind) :
    (bits m b f ν:ℝ) * m ≤ f ν * b ∧ f ν * b < ((bits m b f ν:ℝ) + 1) * m := by
  have h := show 0 ≤ f ν from hf ν
  exact ⟨(le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)⟩

def exponent (m : ℕ) (k : Kind → ℕ) (s : Shape) := ∑ ν, k ν * (m*(tag s ν).rk)

theorem exp_le {f : Kind → ℝ} (hf : 0 ≤ f) {m : ℕ} (hm : 0 < m) (b : ℕ) (s : Shape) :
    exponent m (bits m b f) s ≤ b * levels f s := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil (power f s)) (by positivity))
  rw [power,exponent,Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (bits_prop hf hm b ν).1
    (Nat.cast_nonneg _)).trans_eq (by ring)

def factor (n : ℕ) (s : Shape) := ∏ ν, (tag s ν).C n * 3 ^ ((n+n)*(tag s ν).rk)

theorem factor_pos (n : ℕ) (s : Shape) : 0 < factor n s := by
  apply Finset.prod_pos
  intro ν _
  cases tag s ν <;> unfold Mode.C <;> positivity

theorem rho_sum_le {n e : ℕ} (hn : 2*e+2 ≤ n) {f : Kind → ℝ} (hf : 0 ≤ f)
    (b : ℕ) (s : Shape) :
    ∑ w ∈ tables (n+n) (lim (bits (n+n) b f)) s,
      ((rho (lim (bits (n+n) b f)) s w:ℝ)^e) ≤
      factor n s * ((2:ℝ)^b)^levels f s := by
  let k := bits (n+n) b f
  have h : ∑ w ∈ tables (n+n) (lim k) s, (rho (lim k) s w)^e ≤
      factor n s * ((2:ℕ)^b)^levels f s := by
    refine (rho_sum hn (lim_pos k) s).trans ?_
    simp only [lim,mul_pow,← mul_assoc,← pow_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    have hh := exp_le hf (m:=n+n) (by omega) b s
    simp only [exponent,← mul_assoc] at hh
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh)
  exact_mod_cast h

end ThreeSensors.Arrays

end
