module

public import Rates.HighWeight

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


abbrev Pair (m : ℕ) := Bits m × Bits m
abbrev Slots (m : ℕ) := Fin (10*m)
abbrev Long (m : ℕ) := Slots m → Digit
abbrev Sample (m : ℕ) := Pair m × Long m

variable {m : ℕ} {c : Table} {z : ℝ}

def total (c : Table) (x : Pair m) := ∏ i, c (atBit x.1 i) (atBit x.2 i)
def pair (x : Pair m) (i : Slots m) := (atBit x.1 i,atBit x.2 i)
def tilted (c : Table) (z : ℝ) (u : Bool × Bool) :=
  factor z u.1 * factor z u.2 * c u.1 u.2

theorem pair_inj : Function.Injective (pair (m:=m)) :=
  fun _ _ h => Prod.ext (inject_bits (funext fun i => congrArg Prod.fst (congrFun h i)))
    (inject_bits (funext fun i => congrArg Prod.snd (congrFun h i)))

theorem prod_tilt (x : Pair m) (c : Table) (z : ℝ) :
    ∏ i, tilted c z (pair x i) = (z^m * 9^(9*m))^2 * total c x := by
  unfold tilted pair total
  simp only [Finset.prod_mul_distrib,type_product,sq]

theorem weighted_sum (hc : ∀ a b, 0 < c a b) (hz : 0 < z) (m : ℕ) :
    (z^m * 9^(9*m))^2 * ∑ x : Pair m, total c x ≤
      (100*single c z)^(10*m) := by
  let F := fun y : Slots m → Bool × Bool => ∏ i, tilted c z (y i)
  have hf (y) : 0 ≤ F y := by
    have hv (a) : 0 ≤ factor z a := by unfold factor;split <;> positivity
    exact Finset.prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (hv _) (hv _)) (hc _ _).le
  have he : ∑ y, F y = (100*single c z)^(10*m) := by
    rw [← Fintype.prod_sum (fun (_ : Slots m) => tilted c z),Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,Fintype.sum_prod_type,single,mul_div_cancel₀ _ (by norm_num)]
    rfl
  rw [← he]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image pair)) (fun y _ _ => hf y))
  rw [Finset.sum_image pair_inj.injOn,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun x _ => (prod_tilt x _ _).symm)

theorem tilt_algebra (z s : ℝ) (hz : 0 < z) (m : ℕ) :
    (100*s)^(10*m) = (z^2)^m * (10^(10*m):ℝ)^2 * (s^10/z^2)^m := by
  rw [div_pow,← pow_mul,sq (10^(10*m):ℝ),← mul_pow,show (10:ℝ)*10 = 100 by norm_num,mul_pow]
  field_simp
  rw [pow_mul]

theorem average_score (hc : ∀ a b, 0 < c a b) (hz : 0 < z) (m : ℕ) :
    avg (total c (m:=m)) ≤ ((10:ℝ)*m+1)^2 * (moment c z)^m := by
  have hh := weighted_sum hc hz m
  rw [tilt_algebra _ _ hz] at hh
  have h₁ := pow_le_pow_left₀ (by positivity) (coeff_lower m) 2
  rw [avg,show Fintype.card (Pair m) = _ from Fintype.card_prod (Bits m) (Bits m),
    Nat.cast_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (z^m * (9:ℝ)^(9*m))^2)
  refine hh.trans ?_
  change (z^2)^m * (10^(10*m):ℝ)^2 * (moment c z)^m ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (pow_nonneg (moment_nn c z) m)).trans_eq ?_
  rw [← pow_mul z,mul_comm 2 m,pow_mul]
  ring

theorem score_bound {d : ℕ} (hc : ∀ a b, 0 < c a b) (hz : 0 < z)
    (hd : (moment c z)^100 ≤ (2:ℝ)^d) (k : ℕ) :
    avg (fun x : Sample (1000*k) => total c x.1) ≤
      ((10000:ℝ)*k+1)^2 * 2^((d*10)*k) := by
  rw [avg_prod]
  simp only [avg_const]
  refine (average_score hc hz _).trans (mul_le_mul ?_ (big_power hd k)
    (pow_nonneg (moment_nn _ _) _) (sq_nonneg _))
  push_cast
  exact le_of_eq (by ring)

theorem biased_size (k : ℕ) :
    (2:ℝ)^(4680*k) ≤ ((10000:ℝ)*k+1) * Fintype.card (Bits (1000*k)) := by
  have hh := coeff_lower (1000*k)
  have hu := pow_le_pow_left₀ (by positivity) bias (10*k)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at hu
  have he : 468*(10*k) = 4680*k := by ring
  rw [he,show 9*(100*(10*k)) = 9*(1000*k) by ring,show 10*(100*(10*k)) = 10*(1000*k) by ring] at hu
  push_cast at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (9:ℝ)^(9*(1000*k)))
  exact (hu.trans hh).trans_eq (by ring)

theorem long_size (k : ℕ) :
    Fintype.card (Long (1000*k)) = 2^(60000*k) := by
  simp only [Long,Slots,Digit,Fintype.card_fun,Fintype.card_fin]
  rw [show 64 = 2^6 by decide,← pow_mul,show 6*(10*(1000*k)) = 60000*k by ring]


end ThreeSensors.Projection

end
