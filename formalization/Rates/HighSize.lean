module

public import Rates.HighScale

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


variable {r t p q : ℕ}

theorem bit_size (r t : ℕ) :
    2^(4680*(r*t)) ≤ (10000*(r*t)+1) * Fintype.card (Bits (count r t)) := by
  have h := biased_size (r*t)
  rw [Nat.cast_mul] at h
  exact_mod_cast h

theorem group_size {p : ℕ} [Fact p.Prime] (r : ℕ)
    (ha : 4*2^depth t < p) (hb : p ≤ 8*2^depth t) :
    2^(67090*(r*t)) ≤ Fintype.card (Fin r → ZMod p) ∧
    Fintype.card (Fin r → ZMod p) ≤ 2^(67090*(r*t)+3*r) := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have hh : 67090*(r*t) = depth t*r := by unfold depth; ring
  rw [hh,pow_add,pow_mul (2:ℕ) (depth t),pow_mul (2:ℕ) 3,← mul_pow,mul_comm _ ((2:ℕ)^3)]
  exact ⟨Nat.pow_le_pow_left (by omega) _,Nat.pow_le_pow_left hb _⟩

namespace Large
variable (h : Large r t) {c : ℕ} (hc : c ≤ 2^(67090*(r*t)+3*r))
include h hc

theorem bits_fit :
    2*(2*depth t)*c ≤ 2^short r t * Fintype.card (Bits (count r t)) := by
  have he : short r t + 4680*(r*t) = r*t + (67090*(r*t)+3*r) := by unfold short;ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 10000*(r*t) + 1 by omega)
  calc
    _ = 2*(2*depth t)*(10000*(r*t)+1)*c := by ring
    _ ≤ 2^(r*t) * 2^(67090*(r*t)+3*r) := Nat.mul_le_mul h.overhead hc
    _ = 2^short r t * 2^(4680*(r*t)) := by rw [← pow_add,← pow_add,he]
    _ ≤ _ := by
      refine (Nat.mul_le_mul_left _ (bit_size r t)).trans_eq ?_
      ring

theorem long_fit :
    2*(2*depth t)*c ≤ 2^wide r t * Fintype.card (Long (count r t)) := by
  have he : wide r t + 60000*(r*t) = r*t + (67090*(r*t)+3*r) := by unfold wide;ring
  have hh := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h.overhead
  rw [count,long_size,← pow_add,he,pow_add]
  exact Nat.mul_le_mul hh hc
end Large

theorem prime_above (n : ℕ) : ∃ p : ℕ, p.Prime ∧ 4*2^n < p ∧ p ≤ 8*2^n := by
  obtain ⟨p,hp,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (4*2^n) (by positivity)
  exact ⟨p,hp,ha,by rw [← mul_assoc] at hb;exact hb⟩

theorem hash_prime (n : ℕ) : ∃ q : ℕ, q.Prime ∧ 2^n < q ∧ q ≤ 2^(n+1) := by
  obtain ⟨q,hq,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (2^n) (by positivity)
  exact ⟨q,hq,ha,by rw [pow_succ'];exact hb⟩

end ThreeSensors.Projection

end
