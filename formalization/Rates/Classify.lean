module

public import Rates.VariableDigits

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets

variable {m : ℕ} {k : Kind → ℕ} {x y : Sensor → StringAt m}

def diff (x y : Sensor → StringAt m) : Table m := fun ν j => delta x y ⟨ν,j⟩

theorem diff_mem (hx : ∀ i, x i ∈ strings m k i) (hy : ∀ i, y i ∈ strings m k i)
    (ν : Kind) (j : Fin m) : diff x y ν j ∈ alphabet (k ν) ν :=
  aggregate_mem ν (fun i => string_diff (hx i) (hy i) ⟨ν,j⟩)

theorem diff_bound (hx : ∀ i, x i ∈ strings m k i) (hy : ∀ i, y i ∈ strings m k i)
    (ν : Kind) : entries (diff x y ν) ≤ lim k ν := by
  apply entries_le.mpr
  intro j
  have hh := Finset.mem_product.mp (alphabet_sub _ _ (diff_mem hx hy ν j))
  have he {t : ℤ} (h : t ∈ axis (k ν)) : t.natAbs ≤ lim k ν := by
    rw [← Int.ofNat_le,Int.natCast_natAbs,lim]
    push_cast
    exact mem_axis.mp h
  exact max_le (he hh.1) (he hh.2)

theorem ordinary_zero (hx : ∀ i, x i ∈ strings m k i) (hy : ∀ i, y i ∈ strings m k i)
    (S : Block) (j : Fin m) : (diff x y (some S) j).2 = 0 :=
  Finset.mem_singleton.mp (Finset.mem_product.mp (diff_mem hx hy (some S) j)).2

theorem classify (hx : ∀ i, x i ∈ strings m k i) (hy : ∀ i, y i ∈ strings m k i) :
    ∃ s, diff x y ∈ tables m (lim k) s := by
  let J := Finset.univ.filter fun S => diff x y (some S) ≠ 0
  have hm : ∃ t : Mode, t.good (diff x y none) := by
    by_cases hz : diff x y none = 0
    · exact ⟨.empty,hz⟩
    rcases (minors (diff x y none)).eq_zero_or_pos with he|he
    · exact ⟨.line,hz,he⟩
    · exact ⟨.plane,he⟩
  obtain ⟨t,ht⟩ := hm
  refine ⟨(J,t),mem_tables.mpr fun ν => ⟨?_,diff_bound hx hy ν,?_⟩⟩
  · cases ν with
    | none => exact ht
    | some S =>
      have he : S ∈ J ↔ diff x y (some S) ≠ 0 := by simp [J]
      simp only [tag,he]
      split
      · refine ⟨by assumption,minors_eq_zero.mpr fun i j => ?_⟩
        simp only [wedge,ordinary_zero hx hy,mul_zero,zero_mul,sub_zero]
      · exact not_not.mp (by assumption)
  · cases ν with
    | none => exact fun hn => (hn rfl).elim
    | some S => exact fun _ => ordinary_zero hx hy S

theorem zero_of_bits (hx : ∀ i, x i ∈ strings m k i) (hy : ∀ i, y i ∈ strings m k i)
    (ν : Kind) (h : k ν = 0) : diff x y ν = 0 := by
  have hz (i : Sensor) (w : StringAt m) (hw : w ∈ strings m k i) (j : Fin m) :
      w ⟨ν,j⟩ = 0 := by
    obtain ⟨ha,hb,_⟩ := mem_strings.mp hw ⟨ν,j⟩
    simp only [h,pow_zero] at hb
    omega
  funext j
  change aggregate ν (fun i => x i ⟨ν,j⟩ - y i ⟨ν,j⟩) = 0
  simp only [hz _ _ (hx _),hz _ _ (hy _),sub_zero]
  cases ν <;> simp [aggregate]

theorem levels_pos {a : Kind → ℝ} (ha : 0 ≤ a) {b : ℕ} {s : Shape}
    (hx : ∀ i, x i ∈ strings m (bits m b a) i) (hy : ∀ i, y i ∈ strings m (bits m b a) i)
    (hn : delta x y ≠ 0) (h : diff x y ∈ tables m (lim (bits m b a)) s) :
    0 < levels a s := by
  obtain ⟨⟨ν,j⟩,hj⟩ := Function.ne_iff.mp hn
  have hv : diff x y ν ≠ 0 := fun he => hj (congrFun he j)
  have hp : 0 < a ν := lt_of_le_of_ne (ha ν) fun he =>
    hv (zero_of_bits hx hy ν (by simp [bits,← he]))
  have hr : 0 < (tag s ν).rk := by
    have hg := (mem_tables.mp h ν).1
    cases ht : tag s ν with
    | empty => rw [ht] at hg;exact (hv hg).elim
    | line => exact Nat.zero_lt_one
    | plane => exact Nat.zero_lt_succ _
  have ht : 0 < power a s := by
    exact Finset.sum_pos' (fun i _ => mul_nonneg (ha i) (Nat.cast_nonneg _))
      ⟨ν,Finset.mem_univ _,mul_pos hp (Nat.cast_pos.mpr hr)⟩
  exact Nat.ceil_pos.mpr ht

end ThreeSensors.Arrays

end
