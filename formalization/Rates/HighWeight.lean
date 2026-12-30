module

public import Rates.HighNumbers

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


def term (n k : ℕ) : ℝ := (9:ℝ)^(n-k) * n.choose k

theorem term_pos {n k : ℕ} (h : k ≤ n) : 0 < term n k :=
  mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos h))

theorem adjacent {n k : ℕ} (h : k < n) :
    term n (k+1) * (9*((k:ℝ)+1)) = term n k * ((n:ℝ)-k) := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_add,Nat.cast_one] at e
  unfold term
  rw [show n-k = n-(k+1)+1 by omega,pow_succ]
  linarith only [congrArg (fun t : ℝ => 9^(n-(k+1))*9*t) e]

theorem peak (m : ℕ) : ∀ k ≤ 10*m, term (10*m) k ≤ term (10*m) m := by
  let S := Finset.range (10*m+1)
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image S (term (10*m)) ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hj' : j ≤ 10*m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h (k : ℕ) (hk : k ≤ 10*m) : term (10*m) k ≤ term (10*m) j :=
    h _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have he : j = m := by
    rcases lt_trichotomy j m with hl|he|hg
    · have hl' : (j:ℝ)+1 ≤ m := by exact_mod_cast hl
      have eq := adjacent (n:=10*m) (k:=j) (by omega)
      push_cast at eq
      have hh : 9*((j:ℝ)+1) < 10*m-j := by linarith
      exact False.elim (not_lt_of_ge
        ((mul_le_mul_of_nonneg_right (h (j+1) (by omega)) (by positivity : 0 ≤ 9*((j:ℝ)+1))).trans'
          eq.ge) (mul_lt_mul_of_pos_left hh (term_pos hj')))
    · exact he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hg' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    have eq := adjacent (n:=10*m) (k:=k) hj'
    push_cast at eq
    have hh : (10:ℝ)*m-k < 9*((k:ℝ)+1) := by linarith
    have hs := mul_lt_mul_of_pos_left hh (term_pos (n:=10*m) (k:=k) (by omega))
    have hu := mul_le_mul_of_nonneg_right (h k (by omega)) (by positivity : 0 ≤ 9*((k:ℝ)+1))
    linarith only [eq,hs,hu]
  rwa [he] at h

abbrev Bits (m : ℕ) := ↥(Finset.univ.powersetCard m : Finset (Finset (Fin (10*m))))
theorem bits_card (m : ℕ) : Fintype.card (Bits m) = (10*m).choose m := by
  unfold Bits
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

instance (m : ℕ) : Nonempty (Bits m) :=
  Fintype.card_pos_iff.mp (by rw [bits_card];exact Nat.choose_pos (by omega))

theorem coeff_lower (m : ℕ) :
    (10:ℝ)^(10*m) ≤ ((10:ℝ)*m+1) * (9^(9*m)*Fintype.card (Bits m)) := by
  have hh := Finset.sum_le_card_nsmul (Finset.range (10*m+1)) _ _ fun k hk =>
    peak m k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Finset.card_range,nsmul_eq_mul] at hh
  rw [show (10:ℝ)=1+9 by norm_num,add_pow,bits_card]
  simp only [one_pow,one_mul]
  unfold term at hh
  rw [show 10*m-m = 9*m by omega] at hh
  push_cast at hh
  convert hh using 2
  norm_num

def atBit {m : ℕ} (x : Bits m) (i : Fin (10*m)) := decide (i ∈ x.val)

theorem inject_bits {m : ℕ} : Function.Injective (atBit (m:=m)) := by
  intro x y h
  apply Subtype.ext
  ext i
  simpa [atBit] using congrFun h i

theorem type_product {m : ℕ} (x : Bits m) (z : ℝ) :
    ∏ i, factor z (atBit x i) = z^m * 9^(9*m) := by
  have hx := (Finset.mem_powersetCard.mp x.property).2
  simp only [factor,atBit,decide_eq_true_eq,Finset.prod_ite,Finset.prod_const,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.filter_notMem_eq_sdiff,
    Finset.card_sdiff_of_subset (Finset.subset_univ x.val),Finset.card_univ,Fintype.card_fin,hx]
  rw [show 10*m-m = 9*m by omega]

end ThreeSensors.Projection

end
