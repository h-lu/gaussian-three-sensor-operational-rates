module

public import Rates.Leaf

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.FD.Draw


variable {E : Type} [AddCommGroup E] [Module ℝ E] (X Y Z : Draw E)

def layer : ℕ → ℝ → Prop
  | 0,k => k = 0 ∨ k = 1
  | n+1,k => ∃ s t, layer n s ∧ layer n t ∧ s-t=k

theorem zero_layer (n : ℕ) : layer n 0 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => exact ⟨0,0,ih,ih,sub_zero _⟩

theorem layer_mono {n m : ℕ} {k : ℝ} (h : layer n k) (hm : n ≤ m) : layer m k := by
  induction hm with
  | refl => exact h
  | step h ih => exact ⟨k,0,ih,zero_layer _,sub_zero _⟩

theorem one_layer (n : ℕ) : layer n 1 :=
  layer_mono (n:=0) (Or.inr rfl) (Nat.zero_le n)

theorem layer_neg {n : ℕ} {k : ℝ} (h : layer n k) : layer (n+1) (-k) :=
  ⟨0,k,zero_layer _,h,zero_sub _⟩

theorem integer_layer (k : ℤ) : ∃ n, layer n k := by
  have ht (i : ℕ) : ∃ n, layer n i := by
    induction i with
    | zero => exact ⟨0,by simpa using zero_layer 0⟩
    | succ i ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+2,1,-(i:ℝ),one_layer _,layer_neg h,by push_cast;ring⟩
  rcases Int.eq_nat_or_neg k with ⟨i,rfl|rfl⟩
  · simpa using ht i
  · obtain ⟨n,h⟩ := ht i
    exact ⟨n+1,by simpa using layer_neg h⟩

def ceilingGain (n : ℕ) (D : ℝ) := ∀ k, layer n k → X.increase Y k ≤ D

variable {X Y Z} {n : ℕ} {D : ℝ}
theorem ceilingGain.twice (h : X.ceilingGain Y n D) :
    (X.plus X).ceilingGain Y n (2*D) :=
  fun k hk => (X.joint_increase Y k).trans (mul_le_mul_of_nonneg_left (h k hk) (by norm_num))

theorem ceilingGain.split (h : X.ceilingGain Y n D) : X.branch.ceilingGain Y (n+1) (2*D) := by
  rintro _ ⟨s,t,hs,ht,rfl⟩
  rw [two_mul]
  exact (X.branch_increase Y s t).trans (add_le_add (h s hs) (h t ht))

def Trade (E : Type) [AddCommGroup E] [Module ℝ E] (a b : ℝ) (n : ℕ) (p : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y Z : Draw E) (D : ℝ), 0 ≤ D → X.ceilingGain Y n D →
    X.ceilingGain Z n D → X.ent + (Y.linearForm Z a b).ent - Y.ent - Z.ent ≤
      C * D + p * ((Y.linearForm Z a b).ent - Z.ent)

variable {a b t p : ℝ}

theorem initial_trade (E : Type) [AddCommGroup E] [Module ℝ E] (a b : ℝ) (n : ℕ) :
    Trade E a b n 1 := by
  refine ⟨1,zero_le_one,fun X Y Z D _ h _ => ?_⟩
  have h₁ := h 1 (one_layer n)
  rw [increase,times_one] at h₁
  linarith [le_plus' Y X]

theorem end_trade (E : Type) [AddCommGroup E] [Module ℝ E] (hb : b ≠ 0)
    (ha : layer n (-a)) (hb' : layer n b) :
    Trade E a b n 0 := by
  refine ⟨2,by norm_num,fun X Y Z D _ h₁ h₂ => ?_⟩
  linarith [X.leaf Y Z a hb,h₁ _ hb',h₂ _ ha]

theorem Trade.mono (h : Trade E a b n t) (hb : b ≠ 0) (hp : t ≤ p) :
    Trade E a b n p := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,fun X Y Z D hD hx hy => (hh X Y Z D hD hx hy).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (form_large Y Z a hb)))

theorem Trade.avg (h : Trade E a b n t) (h' : Trade E a b (n+1) p) :
    Trade E a b n ((t+p)/2) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := h'
  refine ⟨A+B,add_nonneg hA hB,fun X Y Z D hd hx hy => ?_⟩
  have h₁ := ha _ _ _ _ (by positivity) hx.twice hy.twice
  have h₂ := hb _ _ _ _ (by positivity) hx.split hy.split
  linarith [X.branch_identity]

end ThreeSensors.FD.Draw

end
