module

public import Rates.Cluster

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)

def tag (z : Coords m) (p : Point X Y Z) :=
  (P.sides p.1,Quantize.round (P.tail (P.diff p.1 - z)),
    Quantize.round (P.output p) - Quantize.round (P.predict (P.words p)))

theorem tag_of_equal {p t : Point X Y Z} {z} (he : P.label p = P.label t) :
    P.tag z p = P.tag z t := by
  have h₁ : P.words p = P.words t := congrArg Prod.fst he
  have h₂ : P.sides p.1 = P.sides t.1 := congrArg Prod.fst h₁
  have h₃ : P.marks p = P.marks t := congrArg Prod.snd he
  unfold marks at h₃
  rw [Prod.mk.injEq] at h₃
  rw [tag,tag,h₁,h₂,h₃.1,h₃.2]

theorem equal_of_tag {p t : Point X Y Z} {z} (he : P.tag z p = P.tag z t)
    (hj : P.J (P.entry p) = P.J (P.entry t)) : P.label p = P.label t := by
  simp only [tag,Prod.mk.injEq] at he
  have h₁ : P.words p = P.words t := Prod.ext he.1 hj
  have h₂ := he.2.2
  rw [h₁,sub_left_inj] at h₂
  have h₃ := round_close he.2.1
  rw [map_sub,map_sub,sub_sub_sub_cancel_right] at h₃
  have hd := P.distinguish p.1.1 p.1.2 p.2 t.1.1 t.1.2 t.2
  have hh : 16 * ‖P.diff p.1 - P.diff t.1‖ ≤ 1 :=
    hd.trans (max_le (round_close h₂) h₃)
  have hi := ((P.intA _).sub (P.intB _)).sub ((P.intA _).sub (P.intB _))
    (x:=P.diff p.1) (y:=P.diff t.1)
  exact Prod.ext h₁ (Prod.ext (sub_eq_zero.mp (hi.zero (by linarith))) h₂)

theorem output_box {p : Point X Y Z} (h : P.loss p ≤ 1) :
    Quantize.round (P.output p) - Quantize.round (P.predict (P.words p)) ∈ box d 1 := by
  let z := Quantize.round (P.output p) - Quantize.round (P.predict (P.words p))
  have he : Quantize.round (real z) = z := by funext i;simp [real,Quantize.round]
  have hh := round_error (P.output p) (P.predict (P.words p))
  have hl := norm_le_norm_sub_add (real z) (P.output p - P.predict (P.words p))
  rw [norm_sub_rev] at hl
  have hd : ‖P.output p - P.predict (P.words p)‖ ≤ 1 := by unfold loss at h;nlinarith
  have hs : ‖real z‖ ≤ 2^1 := by
    change ‖_ - real z‖ ≤ 1 at hh
    linarith
  have hz := round_box hs
  rwa [he] at hz

def costTag (d k g : ℕ) : ℝ := (2:ℝ)^((g+2)*k + 3*d)

theorem tag_count {C : Finset (Point X Y Z)} {W : Finset (Word × Word)}
    {n g : ℕ} {z : Coords m}
    (hc : ∀ p ∈ C, P.sides p.1 ∈ W ∧ P.loss p ≤ 1 ∧
      ‖P.tail (P.diff p.1 - z)‖ ≤ 2^(n+g)) :
    qty (C.image (P.tag z)) ≤ qty W * ((2:ℝ)^n)^k * costTag d k g := by
  let H := W ×ˢ box k (n+g) ×ˢ box d 1
  have hh : C.image (P.tag z) ⊆ H := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h₁,h₂,h₃⟩ := hc p hp
    exact Finset.mem_product.mpr ⟨h₁,Finset.mem_product.mpr ⟨round_box h₃,P.output_box h₂⟩⟩
  apply (qty_le hh).trans
  rw [qty_mul,qty_mul]
  have hb (i j : ℕ) : qty (box i j) ≤ (2:ℝ)^((j+2)*i) := by unfold qty;exact_mod_cast card_box i j
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hb _ _) (hb _ _) (qty_nn _) (by positivity))
    (qty_nn W)).trans_eq ?_
  rw [costTag,show (n+g+2)*k = n*k+(g+2)*k by ring,pow_add,pow_mul,pow_add]
  ring

end ThreeSensors.Cross.Board

end
