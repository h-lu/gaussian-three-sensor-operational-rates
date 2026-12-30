module

public import Solution.Rounded
public import Solution.Fano
public import Solution.LinearBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.FD

open Real Quantize
variable {I : Type} [Fintype I] [Nonempty I] {d : ℕ}

def grid (n : ℕ) (X : I → Coords d) : Setoid I :=
  Setoid.ker fun i => round ((2:ℝ)^n • X i)

omit [Fintype I] [Nonempty I] in
theorem grid_close {n : ℕ} {X : I → Coords d} {i j : I} (h : grid n X i j) :
    (2:ℝ)^n * ‖X i - X j‖ ≤ 1 := by
  simpa only [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)] using
    round_close (x := (2:ℝ)^n • X i) (y := (2:ℝ)^n • X j) h

theorem h_radius (X : I → Coords d) (L : Setoid I) :
    h (grid 0 X) L ≤ log 2 * ((d+1 : ℝ) * (avg (fun i => ‖X i‖)+3)) := by
  obtain ⟨c,hl,he⟩ := LocalCode.packet (fun x : Coords d => ⌈‖x‖⌉₊) round
    measurable_norm.nat_ceil round_measurable (box d) (fun k => (k+2)*d)
    coarse_box (card_box d)
  have hs : Setoid.ker (fun i => c.send (X i)) ⊓ L ≤ grid 0 X := by
    intro i j hij
    change round ((2:ℝ)^0 • X i) = round ((2:ℝ)^0 • X j)
    simpa using (he _ _ hij.1).2
  refine (h_le_of hs).trans ((h_word L c.prefixFree c.nonemptyWords
    (fun i => Set.mem_range_self (f := c.send) (X i))).trans ?_)
  apply mul_le_mul_of_nonneg_left _ log_two_pos.le
  have hlen (i : I) : ((c.send (X i)).length : ℝ) ≤ (d+1 : ℝ)*(‖X i‖+3) := by
    rw [hl]
    push_cast
    nlinarith [Nat.ceil_lt_add_one (norm_nonneg (X i))]
  simpa only [avg_mul,avg_add,avg_const] using avg_mono hlen

theorem h_diameter (X : I → Coords d) (L : Setoid I) (n k : ℕ)
    (hb : ∀ i j, L i j → (2:ℝ)^n * ‖X j - X i‖ ≤ (2:ℝ)^k) :
    h (grid n X) L ≤ log 2 * (((k:ℝ)+3)*d) := by
  refine h_list _ _ fun i T ht hd => ?_
  let f := fun j => round ((2:ℝ)^n • X j) - round ((2:ℝ)^n • X i)
  have inj : Set.InjOn f T := fun j hj l hl eq =>
    hd j hj l hl (sub_left_inj.mp eq)
  have sub : T.image f ⊆ box d (k+1) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have he := round_error ((2:ℝ)^n • X j) ((2:ℝ)^n • X i)
    have hnorm : ‖real (f j)‖ ≤ (2:ℝ)^(k+1) := by
      rw [norm_sub_rev,← smul_sub] at he
      have h₁ := norm_le_norm_sub_add (real (f j)) ((2:ℝ)^n • (X j-X i))
      rw [norm_smul (2^n:ℝ),Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)] at h₁
      rw [pow_succ]
      change ‖real (f j) - _‖ ≤ 1 at he
      linarith [hb i j ((mem_cell _).mp (ht hj)),one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
    have hh : round (real (f j)) = f j := by funext a; simp [Quantize.round,real]
    exact hh ▸ round_box hnorm
  have hcard := (Finset.card_le_card sub).trans (card_box _ _)
  rw [Finset.card_image_of_injOn inj] at hcard
  have hc := Nat.cast_le (α := ℝ) |>.mpr hcard
  push_cast at hc
  rw [show (k:ℝ)+3 = ↑(k+1+2) by push_cast; ring, ← Nat.cast_mul, ← Real.rpow_def_of_pos
    (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
  exact hc

theorem h_predict (X Y : I → Coords d) (L : Setoid I) {n b : ℕ} (hb : b ≤ n)
    (hp : ∀ i j, L i j → Y i = Y j) :
    h (grid n X) L ≤ (n - (b : ℝ)) * log 2 * d +
      log 2 * ((d+1 : ℝ) * (avg (fun i => (2:ℝ)^b * ‖X i - Y i‖)+6)) := by
  let Z i := (2:ℝ)^b • (X i - Y i)
  have hs (i j) (hij : (grid 0 Z ⊓ L) i j) :
      (2:ℝ)^n * ‖X j - X i‖ ≤ (2:ℝ)^(n-b) := by
    have h₁ := grid_close (X := Z) (n := 0) hij.1
    rw [pow_zero,one_mul,norm_sub_rev] at h₁
    unfold Z at h₁
    rw [hp i j hij.2,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^b)] at h₁
    nth_rw 1 [← Nat.sub_add_cancel hb]
    rw [pow_add,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h₁
  have hr := h_radius Z L
  unfold Z at hr
  simp only [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^b)] at hr
  have hd := h_diameter X _ n (n-b) hs
  rw [Nat.cast_sub hb] at hd
  linarith [h_triangle (grid n X) (grid 0 Z) L, log_two_pos]

theorem h_near (X : I → Coords d) (L : Setoid I) (n : ℕ) {K : ℝ}
    (hk : ∀ i j, L i j → (2:ℝ)^n * ‖X i - X j‖ ≤ K) :
    h (grid n X) L ≤ log 2 * ((d+1 : ℝ) * (K+6)) := by
  classical
  let e (i : I) := Quotient.out (Quotient.mk L i)
  have he i : L i (e i) := L.symm' (Quotient.exact (Quotient.out_eq _))
  have hl (i j) (hij : L i j) : X (e i) = X (e j) :=
    congrArg (fun t => X (Quotient.out t)) (Quotient.sound hij)
  have h := h_predict X (fun i => X (e i)) L (le_refl n) hl
  rw [sub_self,zero_mul,zero_mul,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (avg_le fun i => hk i (e i) (he i)) _) (by positivity)) log_two_pos.le)


end ThreeSensors.FD

end
