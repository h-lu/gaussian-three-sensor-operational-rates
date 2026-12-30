module

public import Rates.Marks

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


namespace Quantize
variable {d : ℕ}
def snap (n : ℕ) (x : Coords d) := real (Quantize.round ((2:ℝ)^n • x))

theorem snap_diff (n : ℕ) (x y : Coords d) :
    ‖(2:ℝ)^n • (x-y) - (snap n x - snap n y)‖ ≤ 1 := by
  have he := round_error ((2:ℝ)^n • x) ((2:ℝ)^n • y)
  rw [← smul_sub] at he
  convert he using 3
  funext u
  simp [snap,real]

theorem combine_diff (n : ℕ) (a b : ℚ) (x y u v : Coords d) :
    ‖(2:ℝ)^n • ((a:ℝ) • (x-y) + (b:ℝ) • (u-v)) -
      (((a:ℝ) • snap n x + (b:ℝ) • snap n u) - ((a:ℝ) • snap n y + (b:ℝ) • snap n v))‖ ≤
      ‖(a:ℝ)‖ + ‖(b:ℝ)‖ := by
  let X := (2:ℝ)^n • (x-y) - (snap n x - snap n y)
  let Y := (2:ℝ)^n • (u-v) - (snap n u - snap n v)
  have he : ‖(a:ℝ) • X + (b:ℝ) • Y‖ ≤ ‖(a:ℝ)‖ + ‖(b:ℝ)‖ :=
    (norm_add_le _ _).trans (add_le_add (by rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (snap_diff _ _ _))
      (by rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (snap_diff _ _ _)))
  convert he using 2
  unfold X Y
  module

theorem combine_lattice (n : ℕ) (a b : ℚ) (x y : Coords d) :
    ∃ w, (a.den * (b.den:ℝ)) • ((a:ℝ) • snap n x + (b:ℝ) • snap n y) = real w := by
  have ha : (a.den:ℝ) * (a:ℝ) = a.num := by exact_mod_cast Rat.den_mul_eq_num a
  have hb : (b.den:ℝ) * (b:ℝ) = b.num := by exact_mod_cast Rat.den_mul_eq_num b
  refine ⟨fun i => b.den * a.num * (Quantize.round ((2:ℝ)^n • x) i) +
    a.den * b.num * (Quantize.round ((2:ℝ)^n • y) i),?_⟩
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,snap,real,Int.cast_add,
    Int.cast_mul,Int.cast_natCast,← ha,← hb]
  ring
end Quantize

namespace Model
open Quantize
variable (M : Model)

def parts : M.X →ₗ[ℝ] M.Blocks := LinearMap.pi (fun i => (M.localA i).comp (M.reading i))

theorem parts_rise {v : M.Blocks} (hv : v ∈ M.Y) : M.parts (M.rise v) = v :=
  funext (M.rise_local hv)

theorem foot_inter {A : M.Family} (ha : A ≤ M.Y) {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : M.Blocks →ₗ[ℝ] E) : M.foot A ⊓ (f.comp M.parts).ker = M.foot (A ⊓ f.ker) := by
  apply le_antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,he⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    change f (M.parts (M.rise x)) = 0 at he
    rw [M.parts_rise (ha hx)] at he
    exact he
  rintro _ ⟨x,⟨hx,hf⟩,rfl⟩
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  change f (M.parts (M.rise x)) = 0
  rw [M.parts_rise (ha hx)]
  exact hf

theorem foot_meet {A B : M.Family} (ha : A ≤ M.Y) (hb : B ≤ M.Y) :
    M.foot A ⊓ M.foot B = M.foot (A ⊓ B) := by
  refine le_antisymm ?_ (le_inf (M.foot_sub inf_le_left) (M.foot_sub inf_le_right))
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  have he' : y = x := by rw [← M.parts_rise (hb hy),he,M.parts_rise (ha hx)]
  subst y
  exact ⟨x,⟨hx,hy⟩,rfl⟩

namespace Exception
variable {M} {Ω : Type*} {D : ThreeSensors.Frame Ω M.X} {q : ℚ} (h : M.Exception q)

def Tracks (h : M.Exception q) (i : Sensor) (L : D.Label) (Z : ∀ t, D.I t → M.Letter q) : Prop :=
  ∀ t x y, L t x y →
    h.probe i (M.parts (D.x t x - D.x t y)) = Z t x - Z t y

variable {i j l : Sensor} (o : Order3 i j l) {L : D.Label}
  {X Y : ∀ t, D.I t → M.Letter q}
include o

theorem track_form (hL : D.Within (M.foot (M.panel q i j l)) L)
    (hx : h.Tracks i L X) (hy : h.Tracks j L Y) (a b : ℚ) :
    D.Marks L (fun t => Setoid.ker fun x =>
      (a:ℝ) • snap (D.n t) (X t x) + (b:ℝ) • snap (D.n t) (Y t x))
      (M.foot (h.hide i j l a b)) (M.rankLetter q) := by
  rw [hide,← M.foot_inter (M.panel_le o h)]
  apply ThreeSensors.Frame.marks_lattice _ hL _
    (mul_pos (Nat.cast_pos.mpr a.den_pos) (Nat.cast_pos.mpr b.den_pos))
    (fun _ _ => combine_lattice _ _ _ _ _) (K:=‖(a:ℝ)‖ + ‖(b:ℝ)‖)
  intro t x y he
  rw [LinearMap.comp_apply,h.form_eq,hx _ _ _ he,hy _ _ _ he]
  exact combine_diff _ _ _ _ _ _ _

theorem track_one (hL : D.Within (M.foot (M.panel q i j l)) L)
    (hx : h.Tracks i L X) :
    D.Marks L (fun t => Setoid.ker fun x => snap (D.n t) (X t x))
      (M.foot (h.hide i j l 1 0)) (M.rankLetter q) := by
  rw [hide,form]
  simp only [Rat.cast_one,Rat.cast_zero,one_smul,zero_smul,add_zero,← M.foot_inter (M.panel_le o h)]
  apply ThreeSensors.Frame.marks_lattice _ hL _ zero_lt_one
    (fun t i => ⟨_,one_smul _ _⟩) (K:=1)
  intro t x y he
  rw [LinearMap.comp_apply,hx _ _ _ he]
  exact snap_diff _ _ _

theorem track_two (hL : D.Within (M.foot (M.panel q i j l)) L)
    (hx : h.Tracks i L X) (hy : h.Tracks j L Y) :
    D.Marks L (fun t => Setoid.ker (fun x => snap (D.n t) (X t x)) ⊓
      Setoid.ker (fun x => snap (D.n t) (Y t x)))
      (M.foot (h.blank i j l)) (2*M.rankLetter q) := by
  have hL' := hL
  rw [← M.panel_swap q i j l] at hL'
  have ht := (h.track_one o hL hx).meet (h.track_one o.swap hL' hy)
  rw [M.foot_meet (A:=h.hide i j l 1 0) (B:=h.hide j i l 1 0) (inf_le_left.trans (M.panel_le o h))
    (inf_le_left.trans (M.panel_le o.swap h))] at ht
  have he : h.hide i j l 1 0 ⊓ h.hide j i l 1 0 = h.blank i j l := by
    ext x
    rw [Submodule.mem_inf,h.mem_left,h.mem_left,h.mem_blank,M.panel_swap]
    tauto
  rwa [he,← two_mul] at ht

end Exception
end Model

end ThreeSensors

end
