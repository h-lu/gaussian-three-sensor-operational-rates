module

public import Rates.TreeStep

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.FD.Draw


variable {E : Type} [AddCommGroup E] [Module ℝ E] (X Y Z : Draw E)

variable {a b : ℝ}

theorem Trade.down {n : ℕ} (hb : b ≠ 0) {ε : ℝ} (he : 0 < ε)
    (h : Trade E a b (n+1) (ε/2)) : Trade E a b n ε := by
  have h' (k : ℕ) : Trade E a b n (ε/2 + (1/2)^k) := by
    induction k with
    | zero => exact (initial_trade E a b n).mono hb (by rw [pow_zero];linarith)
    | succ k ih => exact (ih.avg h).mono hb (by rw [pow_succ];linarith)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos he) (by norm_num : (1:ℝ)/2<1)
  exact (h' k).mono hb (by linarith)

theorem inner_trade (E : Type) [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (hb : b ≠ 0) (ha : layer n (-a)) (hb' : layer n b) {ε : ℝ} (he : 0 < ε) :
    Trade E a b 0 ε := by
  have aux (i : ℕ) : (∀ t, 0 < t → Trade E a b i t) → ∀ t, 0 < t → Trade E a b 0 t := by
    induction i with
    | zero => exact id
    | succ i ih =>
      exact fun h => ih fun t ht => (h _ (half_pos ht)).down hb ht
  exact aux n (fun _ ht => (end_trade E hb ha hb').mono hb ht.le) ε he

theorem rational_trade (E : Type) [AddCommGroup E] [Module ℝ E] (p q : ℚ)
    (hq : q ≠ 0) {ε : ℝ} (he : 0 < ε) : Trade E (p:ℝ) q 0 ε := by
  let R : ℝ := p.den * (q.den:ℝ)
  have h₀ : 0 < R := mul_pos (Nat.cast_pos.mpr p.den_pos) (Nat.cast_pos.mpr q.den_pos)
  have h₁ : -(R*(p:ℝ)) = ((-(q.den:ℤ)*p.num:ℤ):ℝ) := by
    have hh : (p.den:ℝ) * (p:ℝ) = p.num := by exact_mod_cast Rat.den_mul_eq_num p
    unfold R
    push_cast
    rw [← hh];ring
  have h₂ : R*(q:ℝ) = (((p.den:ℤ)*q.num:ℤ):ℝ) := by
    have hh : (q.den:ℝ) * (q:ℝ) = q.num := by exact_mod_cast Rat.den_mul_eq_num q
    unfold R
    push_cast
    rw [← hh];ring
  obtain ⟨n,hn⟩ := integer_layer (-(q.den:ℤ)*p.num)
  obtain ⟨m,hm⟩ := integer_layer ((p.den:ℤ)*q.num)
  rw [← h₁] at hn
  rw [← h₂] at hm
  obtain ⟨C,hC,h⟩ := inner_trade E (mul_ne_zero h₀.ne' (by exact_mod_cast hq : (q:ℝ) ≠ 0))
    (layer_mono hn (le_max_left n m)) (layer_mono hm (le_max_right n m)) he
  refine ⟨C,hC,fun X Y Z D hd hx hy => ?_⟩
  have h' := h X Y Z D hd hx hy
  rwa [form_scale Y Z _ _ h₀.ne'] at h'

def diffGain := (Y.plus X.neg).ent - Y.ent
omit [Module ℝ E] in
theorem diffGain_nonneg : 0 ≤ X.diffGain Y := sub_nonneg.mpr (Y.le_plus _)

theorem diff_ceiling {D : ℝ} (hh : X.diffGain Y ≤ D) :
    X.neg.ceilingGain Y 0 D := by
  rintro k (rfl|rfl)
  · rw [increase_zero]; exact (X.diffGain_nonneg Y).trans hh
  · rw [increase,times_one];exact hh

theorem compare_forms (E : Type) [AddCommGroup E] [Module ℝ E] (p q : ℚ)
    (hq : q ≠ 0) {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y Z : Draw E,
      X.ent + (Y.linearForm Z p q).ent - Y.ent - Z.ent ≤
        C*(X.diffGain Y + X.diffGain Z) + η*(Y.ent-X.ent) := by
  have hp : 0 < 1+η := by positivity
  obtain ⟨C,hC,h⟩ := rational_trade E p q hq
    (div_pos he hp)
  refine ⟨(1+η)*C,by positivity,fun X Y Z => ?_⟩
  have h₁ := X.diffGain_nonneg Y
  have h₂ := X.diffGain_nonneg Z
  have h₃ := h X.neg Y Z (X.diffGain Y + X.diffGain Z) (by positivity)
    (X.diff_ceiling Y (le_add_of_nonneg_right h₂)) (X.diff_ceiling Z (le_add_of_nonneg_left h₁))
  rw [ent_neg] at h₃
  field_simp at h₃
  linarith

end ThreeSensors.FD.Draw

end
