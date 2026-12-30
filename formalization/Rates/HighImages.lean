module

public import Rates.HighBooks

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


variable {A B G H : Type} [Fintype A]

def imageOf (f : A → B) := Finset.univ.image f
theorem in_image (f : A → B) (x : A) : f x ∈ imageOf f :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem half_count [Nonempty A] {p : A → Prop} (h : avg (fun x => flag (p x)) ≤ 1/2) :
    Fintype.card A ≤ 2 * (Finset.univ.filter (fun x => ¬ p x)).card := by
  rw [avg,flag_sum,div_le_iff₀ (by positivity)] at h
  have h' : 2 * (Finset.univ.filter p).card ≤ Fintype.card A := by
    exact_mod_cast (show 2 * ((Finset.univ.filter p).card:ℝ) ≤ Fintype.card A by linarith)
  have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ) p
  rw [Finset.card_univ] at he
  omega

variable [AddCommGroup G] [AddCommGroup H] {m : ℕ} (B₀ : Books m G H)

theorem Books.bit_image (hh : B₀.risk ≤ 1/2) :
    Fintype.card (Bits m) ≤ 2 * (imageOf B₀.A).card := by
  let V := Finset.univ.filter (fun x => ¬ B₀.bad x)
  let f (x : Sample m) := ((B₀.A x.1.1,x.1.2),x.2)
  have hs : Set.MapsTo f (↑V)
      (↑((imageOf B₀.A ×ˢ (Finset.univ : Finset (Bits m))) ×ˢ (Finset.univ : Finset (Long m)))) :=
    fun x _ => Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨in_image _ _,Finset.mem_univ _⟩,Finset.mem_univ _⟩
  have hi : Set.InjOn f (↑V) := by
    intro x hx y hy e
    have e₁ : B₀.A x.1.1 = B₀.A y.1.1 := congrArg Prod.fst (congrArg Prod.fst e)
    have e₂ : x.1.2 = y.1.2 := by have h := congrArg Prod.snd (congrArg Prod.fst e);exact h
    have e₃ : x.2 = y.2 := by have h := congrArg Prod.snd e;exact h
    have he := B₀.decodeS x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (by rw [e₁,e₂,e₃])
    exact Prod.ext (Prod.ext (same_bit he e₂ e₃) e₂) e₃
  have hl := (half_count hh).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card_of_injOn f hs hi))
  simp only [Sample,Pair,Fintype.card_prod,Finset.card_product,Finset.card_univ,← mul_assoc] at hl
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hl Fintype.card_pos) Fintype.card_pos

theorem Books.long_image (hh : B₀.risk ≤ 1/2) :
    Fintype.card (Long m) ≤ 2 * (imageOf B₀.W).card := by
  let V := Finset.univ.filter (fun x => ¬ B₀.bad x)
  let f (x : Sample m) := (x.1,B₀.W x.2)
  have hs : Set.MapsTo f (↑V)
      (↑((Finset.univ : Finset (Pair m)) ×ˢ imageOf B₀.W)) :=
    fun x _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,in_image _ _⟩
  have hi : Set.InjOn f (↑V) := by
    intro x hx y hy e
    have e₁ : x.1 = y.1 := by have h := congrArg Prod.fst e;exact h
    have e₂ : B₀.W x.2 = B₀.W y.2 := congrArg Prod.snd e
    have he := B₀.decodeS x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (by rw [e₁,e₂])
    exact Prod.ext e₁ (same_long he e₁)
  have hl := (half_count hh).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card_of_injOn f hs hi))
  simp only [Sample,Fintype.card_prod,Finset.card_product,Finset.card_univ] at hl
  rw [mul_left_comm] at hl
  exact Nat.le_of_mul_le_mul_left hl (by positivity)

end ThreeSensors.Projection

end
