module

public import Rates.Pack

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Frame

open MeasureTheory Filter Real
variable {M : Model} {e : ℕ} {A : M.Frame e} {K : ℝ} {a : Triple}

def width (M : Model) (a : Triple) (c : ℝ) (g b : ℕ) (i : Sensor) : ℕ :=
  ⌈a i * b + c + (g + 3:ℝ) * M.uDim i⌉₊

theorem enough {g b : ℕ} {c : ℝ} (P : A.Pack (b+g) K)
    (h : ∀ i, (2:ℝ)^((M.n i - a i) * b - c) ≤ (P.Z i).card) (i : Sensor) :
    2^((b+g+3)*M.uDim i) ≤ 2^(width M a c g b i) * (P.Z i).card := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have hw : a i * b + c + (g+3:ℝ)*M.uDim i ≤ width M a c g b i := Nat.le_ceil _
  rw [← Real.rpow_natCast (2:ℝ) (width _ _ _ _ _ _),← Real.rpow_natCast (2:ℝ) ((b+g+3)*_)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (by positivity))
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [show M.n i = (M.uDim i:ℝ) from rfl]
  linarith

theorem overhead (hm : M.Valid) (hk : A.Bound K) (ha : 0 ≤ a) {g : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ b : ℕ in atTop, ∃ P : A.Pack (b+g) K,
      ∀ i, (2:ℝ)^((M.n i - a i) * b - c) ≤ (P.Z i).card) :
    M.BoundedOverhead a := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (6*K) (by norm_num : (1:ℝ)<2)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i =>
    a i * (1 + (s:ℝ)) + c + (g+3:ℝ)*M.uDim i + 1 + A.tail i)
  have ht : Tendsto (fun x : ℝ => ⌈x⌉₊+s) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_nat_ceil_atTop
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [ht.eventually h,eventually_ge_atTop 0] with x hx hx'
  let b := ⌈x⌉₊+s
  obtain ⟨P,hp⟩ := hx
  obtain ⟨L,hf,he,hl⟩ := P.code hk hm _ (enough P hp)
  refine ⟨M.policy L,hf,uniform_policy (fun x y hxy =>
    scaled_error hs.le (Nat.le_add_right _ g) (he x y hxy)),fun i => ?_⟩
  have hi : 0 ≤ a i := ha i
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ a i * b + c + (g+3:ℝ)*M.uDim i by positivity)
  have h₂ : a i * (b:ℝ) ≤ a i * (x + 1 + s) := by
    exact mul_le_mul_of_nonneg_left (by unfold b;push_cast;linarith [Nat.ceil_lt_add_one hx']) hi
  have hb : a i * (1 + (s:ℝ)) + c + (g+3:ℝ)*M.uDim i + 1 + A.tail i ≤ max C 0 :=
    (hC (Set.mem_range_self i)).trans (le_max_left _ _)
  refine (hl i).trans ?_
  unfold width
  change ↑⌈a i * b + c + (g+3:ℝ)*M.uDim i⌉₊ + A.tail i ≤ _
  linarith

end ThreeSensors.Model.Frame

end
