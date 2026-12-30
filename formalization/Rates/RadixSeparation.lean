module

public import Rates.RadixWidth

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Radix.Design


variable {q : ℚ} (D : Design q)

def shifts (g a : ℕ) : Coords 1 := fun _ => (2:ℝ)^g * a

theorem small_int {z : ℤ} {T : ℝ} (ht : 0 < T) (he : |T * (z:ℝ)| < T) : z = 0 := by
  rw [abs_mul,abs_of_pos ht] at he
  have he' := (mul_lt_mul_iff_right₀ ht).mp (he.trans_eq (mul_one T).symm)
  have : |z| < 1 := by exact_mod_cast he'
  rw [abs_lt] at this
  omega

theorem size_shift (g b : ℕ) {i x} (hx : x ∈ D.alphabet i (D.depth b)) :
    ‖shifts g x‖ ≤ 2^(b+g) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [shifts,Real.norm_of_nonneg (by positivity),pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_right (D.offset_size b hx) (by positivity)

theorem separated {g a b : ℕ} (hg : 1 < (2:ℝ)^g)
    (h : ‖shifts g a - shifts g b‖ ≤ 1) : a = b := by
  have hh := (norm_le_pi_norm (shifts g a - shifts g b) 0).trans_lt (h.trans_lt hg)
  simp only [shifts,Pi.sub_apply,Real.norm_eq_abs,← mul_sub] at hh
  have he := small_int (z:=(a:ℤ)-b) (by positivity : 0 < (2:ℝ)^g) (by push_cast;exact hh)
  omega

def limit (q : ℚ) : ℝ := ∑ i, |(coeff q i : ℝ)| * 2

theorem shrink {g n : ℕ} (hg : limit q < (2:ℝ)^g)
    (Y : Sensor → ℝ) (hy : ∑ i, (coeff q i : ℝ) * Y i = 0)
    {x y : Sensor → ℕ} (hx : ∀ i, x i ∈ D.alphabet i n) (hy' : ∀ i, y i ∈ D.alphabet i n)
    (he : ∀ i, |Y i - ((2:ℝ)^g * x i - (2:ℝ)^g * y i)| ≤ 2) :
    |Y 0 - Y 1| ≤ 4 := by
  let e := fun i => Y i - ((2:ℝ)^g * x i - (2:ℝ)^g * y i)
  let z := ∑ i, coeff q i * ((x i:ℤ) - y i)
  have hz : (2:ℝ)^g * z = -(∑ i, (coeff q i:ℝ) * e i) := by
    rw [← zero_sub,← hy,← Finset.sum_sub_distrib]
    unfold z
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold e
    ring
  have hh : z = 0 := by
    apply small_int (by positivity : 0 < (2:ℝ)^g)
    rw [hz,abs_neg]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hg
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  have h0 : (x 0:ℝ) - y 0 = (x 1:ℝ) - y 1 := by exact_mod_cast D.equal_diff hx hy' hh
  have h1 := abs_le.mp (he 0)
  have h2 := abs_le.mp (he 1)
  rw [← mul_sub,h0,mul_sub] at h1
  apply abs_le.mpr
  constructor <;> linarith

end ThreeSensors.Radix.Design

end
