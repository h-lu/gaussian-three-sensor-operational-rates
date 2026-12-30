module

public import Rates.OneScale

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

open Quantize
variable {m b : ℕ} {U : Type}

abbrev Axis (m b : ℕ) (U : Type) := BoxPoint m b × U
def num (x : BoxPoint m b) : Coords m := fun i => (x i).val
def val (x : Axis m b U) := num x.1

theorem int_num (x : BoxPoint m b) : integral (num x) :=
  fun i => ⟨(x i).val,by simp [num]⟩
theorem num_inj : Function.Injective (num (m:=m) (b:=b)) := by
  intro x y e
  funext i
  exact Fin.ext (Nat.cast_injective (R:=ℝ) (congrFun e i))

theorem num_le (x : BoxPoint m b) : ‖num x‖ ≤ 2^b := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [num,Real.norm_of_nonneg (by positivity)]
  exact_mod_cast (x i).isLt.le

def bin (n : ℕ) (x : Coords m) := Quantize.round (((2:ℝ)^n)⁻¹ • x)

theorem near_bin (n : ℕ) {x y : Coords m} (h : bin n x = bin n y) : ‖x-y‖ ≤ 2^n := by
  have hh := round_close (x:=((2:ℝ)^n)⁻¹ • x) (y:=((2:ℝ)^n)⁻¹ • y) h
  rwa [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀
    (by positivity : (0:ℝ)<2^n),mul_one] at hh

theorem bin_num (n : ℕ) (x : BoxPoint m b) (i) :
    bin n (num x) i = (((x i).val / 2^n : ℕ) : ℤ) := by
  change ⌊((2:ℝ)^n)⁻¹ * ((x i).val:ℝ)⌋ = _
  rw [inv_mul_eq_div,← Nat.cast_ofNat (n:=2) (R:=ℝ),← Nat.cast_pow,
    Int.floor_div_natCast,Int.floor_natCast,Int.natCast_ediv]

theorem bin_equal (n : ℕ) (x y : BoxPoint m b) :
    bin n (num x) = bin n (num y) ↔
    ∀ i, (x i).val / 2^n = (y i).val / 2^n := by
  simp only [funext_iff,bin_num,Int.natCast_inj]

theorem bin_full (x y : BoxPoint m b) : bin b (num x) = bin b (num y) :=
  (bin_equal _ _ _).mpr fun i => by rw [Nat.div_eq_of_lt (x i).isLt,Nat.div_eq_of_lt (y i).isLt]

def low (n : ℕ) (x : BoxPoint m b) : BoxPoint m n :=
  fun i => ⟨(x i).val % 2^n,Nat.mod_lt _ (by positivity)⟩

def replace {n : ℕ} (hn : n ≤ b) (x : BoxPoint m b) (y : BoxPoint m n) : BoxPoint m b :=
  fun i => ⟨(y i).val + 2^n*((x i).val / 2^n),by
    have h₀ : (x i).val < 2^(b-n)*2^n := by rw [← pow_add,Nat.sub_add_cancel hn];exact (x i).isLt
    have h₁ := (Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ)<2^n)).mpr h₀
    have h₂ := Nat.mul_le_mul_left (2^n) (Nat.succ_le_of_lt h₁)
    rw [← pow_add,Nat.add_sub_of_le hn,Nat.mul_succ] at h₂
    have := (y i).isLt
    omega⟩

theorem replace_bin {n : ℕ} (hn : n ≤ b) (x : BoxPoint m b) (y : BoxPoint m n) :
    bin n (num (replace hn x y)) = bin n (num x) := by
  rw [bin_equal]
  intro i
  dsimp only [replace]
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (y i).isLt,zero_add]

theorem replace_low {n : ℕ} (hn : n ≤ b) (x y : BoxPoint m b)
    (h : bin n (num y) = bin n (num x)) : replace hn x (low n y) = y := by
  funext i
  apply Fin.ext
  dsimp only [replace,low]
  rw [← (bin_equal n y x).mp h i,Nat.mod_add_div]

theorem low_replace {n : ℕ} (hn : n ≤ b) (x : BoxPoint m b) (y : BoxPoint m n) :
    low n (replace hn x y) = y := by
  funext i
  apply Fin.ext
  dsimp only [replace,low]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (y i).isLt]

theorem bin_count [Fintype U] {n : ℕ} (hn : n ≤ b) (x : Axis m b U) :
    qty (part Finset.univ (bin n ∘ val) (bin n (val x)) : Finset (Axis m b U)) =
      ((2:ℝ)^n)^m * Fintype.card U := by
  let A : Finset (Axis m b U) := part Finset.univ (bin n ∘ val) (bin n (val x))
  have he : A.card = (Finset.univ : Finset (Axis m n U)).card := by
    refine Finset.card_bij' (fun p _ => (low n p.1,p.2))
      (fun p _ => (replace hn x.1 p.1,p.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p _
      exact mem_part.mpr ⟨Finset.mem_univ _,replace_bin hn x.1 p.1⟩
    · intro p hp
      exact Prod.ext (replace_low hn x.1 p.1 (mem_part.mp hp).2) rfl
    intro p _
    exact Prod.ext (low_replace hn x.1 p.1) rfl
  change (A.card:ℝ) = _
  simp [he,Axis,BoxPoint]

theorem val_mult [Fintype U] (A : Finset (Axis m b U)) (z : Coords m) :
    qty (part A val z) ≤ Fintype.card U := by
  have he : Set.InjOn (@Prod.snd (BoxPoint m b) U) (part A val z : Finset (Axis m b U)) :=
    fun p hp t ht e => Prod.ext (num_inj ((mem_part.mp hp).2.trans (mem_part.mp ht).2.symm)) e
  have hh := qty_inj (S:=part A val z) Prod.snd (fun _ _ => Finset.mem_univ _) he
  simpa only [qty,Finset.card_univ] using hh

theorem near_code {n j : ℕ} {x y : Coords m}
    (h : ‖x-y‖ ≤ 2^j * (2:ℝ)^n) : bin n x - bin n y ∈ box m (j+1) := by
  let z := bin n x - bin n y
  have he : Quantize.round (real z) = z := by funext i;simp [Quantize.round,real]
  have hv := round_error (((2:ℝ)^n)⁻¹ • x) (((2:ℝ)^n)⁻¹ • y)
  change ‖_ - real z‖ ≤ 1 at hv
  rw [← smul_sub,norm_sub_rev] at hv
  have hh := norm_le_norm_sub_add (real z) (((2:ℝ)^n)⁻¹ • (x-y))
  have hz : ‖((2:ℝ)^n)⁻¹ • (x-y)‖ ≤ 2^j := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact h
  have hc : ‖real z‖ ≤ 2^(j+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]
  have ht := round_box hc
  rwa [he] at ht


end ThreeSensors.Cross

end
