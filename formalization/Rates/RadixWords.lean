module

public import Rates.Radix

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Radix.Design


variable {q : ℚ} (D : Design q)

def join (t : ℕ × ℕ) := t.1 + D.B * t.2
def alphabet (i : Sensor) : ℕ → Finset ℕ
| 0 => {0}
| n+1 => ((Finset.range (D.counts i)) ×ˢ alphabet i n).image D.join

theorem card (i : Sensor) (n : ℕ) : (D.alphabet i n).card = (D.counts i)^n := by
  induction n with
  | zero => simp [alphabet]
  | succ n ih =>
    rw [alphabet,Finset.card_image_of_injOn,Finset.card_product,Finset.card_range,ih,pow_succ']
    rintro ⟨x,y⟩ h ⟨z,w⟩ h' e
    have hx := (Finset.mem_range.mp (Finset.mem_product.mp h).1).trans_le (D.good i).2
    have hz := (Finset.mem_range.mp (Finset.mem_product.mp h').1).trans_le (D.good i).2
    change x + D.B*y = z + D.B*w at e
    have ex := congrArg (fun a => a % D.B) e
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hz] at ex
    change x = z at ex
    rw [ex] at e
    exact Prod.ext ex (Nat.eq_of_mul_eq_mul_left (by have := D.base;omega) (Nat.add_left_cancel e))

theorem ne (i : Sensor) (n : ℕ) : (D.alphabet i n).Nonempty := by
  rw [← Finset.card_pos,D.card]
  exact pow_pos (Nat.zero_lt_of_lt (D.good i).1) _

theorem split {i : Sensor} {n x : ℕ} (hx : x ∈ D.alphabet i (n+1)) :
    ∃ u v : ℕ, u < D.counts i ∧ v ∈ D.alphabet i n ∧ x = u + D.B*v := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨u,v,Finset.mem_range.mp (Finset.mem_product.mp h).1,(Finset.mem_product.mp h).2,rfl⟩

theorem size {i : Sensor} {n x : ℕ} (hx : x ∈ D.alphabet i n) : x < D.B^n := by
  induction n generalizing x with
  | zero => simp [alphabet] at hx; simp [hx]
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := D.split hx
    have h := Nat.mul_le_mul_left D.B (show v+1 ≤ D.B^n from ih hv)
    rw [pow_succ',mul_add,mul_one] at *
    have := hu.trans_le (D.good i).2
    omega

theorem equal_diff {n : ℕ} {x y : Sensor → ℕ} (hx : ∀ i, x i ∈ D.alphabet i n)
    (hy : ∀ i, y i ∈ D.alphabet i n)
    (he : ∑ i, coeff q i * ((x i:ℤ) - y i) = 0) :
    (x 0:ℤ) - y 0 = x 1 - (y 1:ℤ) := by
  induction n generalizing x y with
  | zero =>
    simp [alphabet] at hx hy
    simp [hx,hy]
  | succ n ih =>
    choose a u ha hu hx' using fun i => D.split (hx i)
    choose b v hb hv hy' using fun i => D.split (hy i)
    have he' : (∑ i, coeff q i * ((a i:ℤ) - b i)) +
        D.B * (∑ i, coeff q i * ((u i:ℤ) - v i)) = 0 := by
      rw [← he,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hx',hy']
      push_cast
      ring
    obtain ⟨hz,hd⟩ := D.cancel (fun i => (a i:ℤ) - b i)
      (fun i => by have := ha i;have := hb i;omega)
      ⟨-∑ i, coeff q i * ((u i:ℤ) - v i),by rw [mul_neg];exact eq_neg_of_add_eq_zero_left he'⟩
    rw [hz,zero_add,mul_eq_zero] at he'
    have hp : (D.B:ℤ) ≠ 0 := by have := D.base;omega
    have hh := ih hu hv (he'.resolve_left hp)
    rw [hx',hx',hy',hy']
    push_cast
    linear_combination hd 0 1 + (D.B:ℤ)*hh

end ThreeSensors.Radix.Design

end
