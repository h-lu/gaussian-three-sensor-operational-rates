module

public import Solution.Generators
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



theorem square_sum {T B : ℕ} {f : ℕ → ℝ} (h : ∀ j ∈ Finset.Ico 1 (T+1),
    f j * (j : ℝ)^2 ≤ B) : ∑ j ∈ Finset.Ico 1 (T+1), f j ≤ 2 * B := by
  let g (j : ℕ) := -(2*(B:ℝ)) / j
  have hh (j) (hj : j ∈ Finset.Ico 1 (T+1)) : f j ≤ g (j+1) - g j := by
    have hp := (Finset.mem_Ico.mp hj).1
    have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hp
    have h₂ : 0 < (j:ℝ) := by linarith
    unfold g
    push_cast
    have h₃ := (le_div_iff₀ (by positivity : 0 < (j:ℝ)^2)).mpr (h _ hj)
    refine h₃.trans ?_
    field_simp
    nlinarith
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_Ico_sub g (by omega)]
  unfold g
  push_cast
  have h0 : -(2*(B:ℝ)) / ((T:ℝ)+1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  linarith

theorem nat_square_sum {T B : ℕ} {f : ℕ → ℕ} (h : ∀ j ∈ Finset.Ico 1 (T+1),
    f j * j^2 ≤ B) : ∑ j ∈ Finset.Ico 1 (T+1), f j ≤ 2 * B := by
  have hh := square_sum (T:=T) (B:=B) (f:=fun j => (f j:ℝ)) fun j hj => by
    exact_mod_cast h _ hj
  exact_mod_cast hh

theorem moment {X : Type} (S : Finset X) (q : X → ℕ) (k : ℕ)
    {T B : ℕ} (hr : ∀ x ∈ S, 1 ≤ q x ∧ q x ≤ T)
    (hc : ∀ j ∈ Finset.Ico 1 (T+1), (S.filter fun x => q x = j).card * j^(k+2) ≤ B) :
    ∑ x ∈ S, q x ^ k ≤ 2 * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (g:=q) (t:=Finset.Ico 1 (T+1))
    (fun x hx => Finset.mem_Ico.mpr ⟨(hr _ hx).1, Nat.lt_succ_of_le (hr _ hx).2⟩)]
  apply nat_square_sum
  intro j hj
  have he (x) (hx : x ∈ S.filter fun x => q x = j) : q x ^ k = j ^ k :=
    congrArg (· ^ k) (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul,mul_assoc,← pow_add]
  exact hc _ hj

def band (L : ℕ) := Finset.Icc (-(L:ℤ)) (L:ℤ)
def tile (L : ℕ) := band L ×ˢ band L
abbrev Row := ℤ × ℤ
abbrev Rows (m : ℕ) := Fin m → Row

def mag (v : Row) : ℕ := max v.1.natAbs v.2.natAbs
def wedge (v w : Row) : ℤ := v.1 * w.2 - v.2 * w.1
def entries {m : ℕ} (v : Rows m) := Finset.univ.sup fun i => mag (v i)
def minors {m : ℕ} (v : Rows m) :=
  Finset.univ.sup fun p : Fin m × Fin m => (wedge (v p.1) (v p.2)).natAbs

variable {L m : ℕ} {v : Rows m}

@[simp] theorem mem_band {x : ℤ} : x ∈ band L ↔ x.natAbs ≤ L := by
  rw [band,Finset.mem_Icc]
  omega

@[simp] theorem mem_tile {x : Row} : x ∈ tile L ↔ mag x ≤ L := by
  simp [tile,mag]

theorem card_band (hL : 0 < L) : (band L).card ≤ 3*L := by
  rw [band,Int.card_Icc]
  omega

theorem card_tile (hL : 0 < L) : (tile L).card ≤ (3*L)^2 := by
  rw [tile,Finset.card_product,sq]
  exact Nat.mul_le_mul (card_band hL) (card_band hL)

theorem mag_le (v : Rows m) (i : Fin m) : mag (v i) ≤ entries v :=
  Finset.le_sup (f:=fun j => mag (v j)) (Finset.mem_univ i)

theorem wedge_le (v : Rows m) (i j : Fin m) :
    (wedge (v i) (v j)).natAbs ≤ minors v :=
  Finset.le_sup (f:=fun p : Fin m × Fin m => (wedge (v p.1) (v p.2)).natAbs)
    (Finset.mem_univ (i,j))

theorem entries_le : entries v ≤ L ↔ ∀ i, mag (v i) ≤ L := by simp [entries]

theorem minors_le : minors v ≤ L ↔ ∀ i j, (wedge (v i) (v j)).natAbs ≤ L := by
  simp [minors]

theorem entries_eq_zero : entries v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hx := mag_le v i
    rw [h] at hx
    simp [mag] at hx
    exact Prod.ext hx.1 hx.2
  · rintro rfl; simp [entries,mag]

theorem minors_eq_zero : minors v = 0 ↔ ∀ i j, wedge (v i) (v j) = 0 := by
  rw [← Nat.le_zero,minors_le];simp

theorem minors_bound (h : entries v ≤ L) : minors v ≤ 2 * L^2 := by
  refine minors_le.mpr fun i j => ?_
  have hi := max_le_iff.mp (entries_le.mp h i)
  have hj := max_le_iff.mp (entries_le.mp h j)
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,sq]
  exact Nat.add_le_add (Nat.mul_le_mul hi.1 hj.2) (Nat.mul_le_mul hi.2 hj.1)

end ThreeSensors.Arrays

end
