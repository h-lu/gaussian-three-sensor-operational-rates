module

public import Rates.FlexiblePack

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Radix


variable {q : ℚ} {i j l : Sensor}

def coeff (q : ℚ) : Sensor → ℤ := ![q.num,-(q.den:ℤ),(q.den:ℤ) - q.num]

theorem sum_zero (q : ℚ) : ∑ i, coeff q i = 0 := by
  rw [Fin.sum_univ_three]
  change q.num + -(q.den:ℤ) + ((q.den:ℤ) - q.num) = 0
  ring

theorem prime_pair (q : ℚ) (o : Order3 i j l) : IsCoprime (coeff q i) (coeff q j) := by
  have h : IsCoprime q.num (q.den:ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using (show q.num.natAbs.gcd q.den = 1 from q.reduced))
  have a : IsCoprime q.num ((q.den:ℤ) - q.num) := by
    simpa [sub_eq_add_neg] using h.add_mul_left_right (-1)
  have b : IsCoprime (-(q.den:ℤ)) ((q.den:ℤ) - q.num) := by
    simpa [sub_eq_add_neg,add_comm] using (h.symm.neg_left.neg_right.add_mul_left_right (-1))
  rcases o.enum with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact h.neg_right
  · exact a
  · exact h.neg_right.symm
  · exact b
  · exact a.symm
  exact b.symm

theorem nonzero (h₀ : q ≠ 0) (h₁ : q ≠ 1) (i : Sensor) : coeff q i ≠ 0 := by
  have hn := q.den_pos
  have hq := q.num_div_den
  fin_cases i
  · change q.num ≠ 0
    intro e
    rw [e,Int.cast_zero,zero_div] at hq
    exact h₀ hq.symm
  · change -(q.den:ℤ) ≠ 0
    omega
  change (q.den:ℤ)-q.num ≠ 0
  intro e
  rw [← sub_eq_zero.mp e,Int.cast_natCast,div_self (by positivity)] at hq
  exact h₁ hq.symm

theorem large (h₀ : q ≠ 0) (h₁ : q ≠ 1) (h₂ : ¬ harmonic q)
    (hm : ∀ k, (coeff q k).natAbs ≤ (coeff q i).natAbs) : 3 ≤ (coeff q i).natAbs := by
  by_contra! h
  have h₃ : q.num.natAbs ≤ 2 := le_trans (hm 0) (by omega)
  have h₄ : (-(q.den:ℤ)).natAbs ≤ 2 := le_trans (hm 1) (by omega)
  have h₅ : ((q.den:ℤ)-q.num).natAbs ≤ 2 := le_trans (hm 2) (by omega)
  have a : q.num ≠ 0 := nonzero h₀ h₁ 0
  have b : (q.den:ℤ)-q.num ≠ 0 := nonzero h₀ h₁ 2
  have := q.den_pos
  have c : (q.num = -1 ∧ q.den = 1) ∨ (q.num = 2 ∧ q.den = 1) ∨
      (q.num = 1 ∧ q.den = 2) := by omega
  apply h₂
  unfold harmonic
  have e := q.num_div_den
  rcases c with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] at e <;>
    norm_num at e <;> simp [← e]

structure Design (q : ℚ) where
  B : ℕ
  counts : Sensor → ℕ
  base : 1 < B
  good : ∀ i, 1 < counts i ∧ counts i ≤ B
  gain : B < counts 0 * counts 1 * counts 2
  cancel : ∀ x : Sensor → ℤ, (∀ i, (x i).natAbs < counts i) →
    (B:ℤ) ∣ (∑ i, coeff q i * x i) → (∑ i, coeff q i * x i) = 0 ∧ ∀ i j, x i = x j

theorem collapse (h₀ : q ≠ 0) (h₁ : q ≠ 1) (o : Order3 i j l)
    {x : Sensor → ℤ} (hx : (x j - x l).natAbs < (coeff q i).natAbs)
    (he : ∑ k, coeff q k * x k = 0) : ∀ a b, x a = x b := by
  have hz := sum_zero q
  rw [o.sum] at hz he
  have ht : coeff q j * (x j - x l) = coeff q i * (x l - x i) := by
    linear_combination he - x l * hz
  have hjl := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((prime_pair q o).dvd_of_dvd_mul_left ⟨_,ht⟩) hx)
  rw [hjl,sub_self,mul_zero] at ht
  have hli := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (nonzero h₀ h₁ _))
  have hh (a : Sensor) : x a = x l := by rcases o.cases a with rfl | rfl | rfl <;> grind
  exact fun a b => (hh a).trans (hh b).symm

theorem design_exists (h₀ : q ≠ 0) (h₁ : q ≠ 1) (h₂ : ¬ harmonic q) : Nonempty (Design q) := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => (coeff q i).natAbs)
    Finset.univ_nonempty
  let P := (coeff q i).natAbs
  have hmax (k) : (coeff q k).natAbs ≤ P := hm k (Finset.mem_univ _)
  have hp : 3 ≤ P := large h₀ h₁ h₂ hmax
  obtain ⟨j,l,o⟩ := Order3.with_first i
  let u (k : Sensor) := if k = i then 2*P+1 else if k = j then 2 else P-1
  have ui : u i = 2*P+1 := ite_eq_left rfl
  have uj : u j = 2 := by simp [u,o.ij.symm]
  have ul : u l = P-1 := by simp [u,o.il.symm,o.jl.symm]
  refine ⟨⟨3*P^2,u,by nlinarith,?_,?_,?_⟩⟩
  · intro k
    have he : 2*P+1 ≤ 3*P^2 := by nlinarith
    rcases o.cases k with rfl | rfl | rfl <;> omega
  · have prod : u 0 * u 1 * u 2 = u i * u j * u l := by
      rw [← Fin.prod_univ_three u,o.univ,Finset.prod_insert (by simp [o.ij,o.il]),
        Finset.prod_insert (by simp [o.jl]),Finset.prod_singleton,mul_assoc]
    rw [prod,ui,uj,ul]
    have h : P-1+1 = P := by omega
    nlinarith [congrArg (fun t => t*P) h]
  intro x hx hd
  have hj : (x j).natAbs < 2 := (hx j).trans_eq uj
  have hl : (x l).natAbs < P-1 := (hx l).trans_eq ul
  have hi : (x i).natAbs < 2*P+1 := (hx i).trans_eq ui
  have hl' : (x j - x l).natAbs < P := by omega
  have hsum : (∑ k, coeff q k * x k).natAbs < (↑(3*P^2:ℕ):ℤ).natAbs := by
    rw [o.sum,Int.natAbs_natCast]
    refine lt_of_le_of_lt ((Int.natAbs_add_le _ _).trans
      (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)) ?_
    simp only [Int.natAbs_mul]
    apply lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (hmax i)) (Nat.mul_le_mul_right _ (hmax j)))
      (Nat.mul_le_mul_right _ (hmax l)))
    rw [← mul_add,← mul_add]
    nlinarith [show (x i).natAbs + (x j).natAbs + (x l).natAbs < 3*P by omega]
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsum
  exact ⟨he,collapse h₀ h₁ o hl' he⟩


end ThreeSensors.Radix

end
