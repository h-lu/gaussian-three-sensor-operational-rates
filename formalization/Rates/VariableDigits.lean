module

public import Rates.Normalized
public import Solution.OffsetSize

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets

abbrev grid (m : ℕ) : Counts := fun _ => m
abbrev StringAt (m : ℕ) := Digits (grid m)

def strings (m : ℕ) (k : Kind → ℕ) (i : Sensor) : Finset (StringAt m) :=
  Fintype.piFinset fun a : Slot (grid m) =>
    if used i a.1 then Finset.Ico (0:ℤ) (2^k a.1) else {0}

variable {m : ℕ} {k : Kind → ℕ} {i : Sensor} {x y : StringAt m}

theorem mem_strings : x ∈ strings m k i ↔ ∀ a, 0 ≤ x a ∧ x a < 2^k a.1 ∧
    (¬used i a.1 → x a = 0) := by
  rw [strings,Fintype.mem_piFinset]
  apply forall_congr'
  intro a
  by_cases h : used i a.1
  · simp [h]
  · simp only [h,↓reduceIte,Finset.mem_singleton,not_false_eq_true,true_implies]
    exact ⟨fun e => ⟨e.ge,e.trans_lt (by positivity),e⟩,fun h => h.2.2⟩

theorem zero_string (m : ℕ) (k : Kind → ℕ) (i : Sensor) : 0 ∈ strings m k i :=
  mem_strings.mpr fun a => ⟨le_rfl,by simp,fun _ => rfl⟩

theorem single_string (hx : x ∈ strings m k i) :
    ∀ j, (Pi.single i x : Sensor → StringAt m) j ∈ strings m k j := by
  intro j
  by_cases h : j = i
  · subst j; simpa
  · rw [Pi.single_eq_of_ne h]
    exact zero_string _ _ _

theorem string_abs (hx : x ∈ strings m k i) (a : Slot (grid m)) : |(x a:ℝ)| ≤ 2^k a.1 := by
  obtain ⟨hl,hu,_⟩ := mem_strings.mp hx a
  rw [abs_of_nonneg (by exact_mod_cast hl)]
  exact_mod_cast hu.le

theorem string_mem {M : Model} {d : ℕ} (F : Family M d) {g : Slot (grid m) → Coords d}
    (hx : x ∈ strings m k i) : F.output g i x ∈ M.U i := by
  apply F.output_mem (k:=Finset.univ.sup k)
  refine mem_digitSet.mpr fun a => ?_
  obtain ⟨hl,hu,hz⟩ := mem_strings.mp hx a
  exact ⟨hl,hu.trans_le (pow_le_pow_right₀ (by norm_num)
    (Finset.le_sup (f:=k) (Finset.mem_univ a.1))),hz⟩

theorem string_diff (hx : x ∈ strings m k i) (hy : y ∈ strings m k i)
    (a : Slot (grid m)) : |x a - y a| ≤ 2^k a.1 := by
  obtain ⟨h₁,h₂,_⟩ := mem_strings.mp hx a
  obtain ⟨h₃,h₄,_⟩ := mem_strings.mp hy a
  rw [abs_le]
  omega

def places (m : ℕ) (k : Kind → ℕ) (i : Sensor) := ∑ ν, if used i ν then k ν * m else 0

theorem string_card (m : ℕ) (k : Kind → ℕ) (i : Sensor) :
    (strings m k i).card = 2^places m k i := by
  have hc (ν) : (Finset.Ico (0:ℤ) (2^k ν)).card = 2^k ν := by
    rw [Int.card_Ico,sub_zero,← Int.natCast_inj,Int.toNat_of_nonneg (by positivity)]
    push_cast; rfl
  rw [strings,Fintype.card_piFinset,Fintype.prod_sigma,places,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun ν _ => ?_
  by_cases h : used i ν
  · simp [h,grid,hc,pow_mul]
  · simp [h]

theorem grant_eq (z : Block → ℝ) (u : ℝ) (i : Sensor) :
    Model.grant z u i = ∑ ν, if used i ν then weight z u ν else 0 := by
  rw [Fintype.sum_option];simp [Model.grant,incident,used,weight]

theorem card_lower {z : Block → ℝ} {u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hm : 0 < m)
    (b : ℕ) (i : Sensor) :
    (2:ℝ)^(Model.grant z u i * b - (Fintype.card Kind:ℝ)*m) ≤
      (strings m (bits m b (weight z u)) i).card := by
  rw [string_card,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [grant_eq,places,Finset.sum_mul,Nat.cast_sum,sub_le_iff_le_add]
  have he : (Fintype.card Kind:ℝ)*m = ∑ _ : Kind, (m:ℝ) := by simp
  rw [he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ν _
  by_cases h : used i ν
  · simp only [h,↓reduceIte,Nat.cast_mul]
    exact (bits_prop (weight_nonneg hz hu) hm b ν).2.le.trans_eq (by ring)
  · simp [h]

end ThreeSensors.Arrays

end
