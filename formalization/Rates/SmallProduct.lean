module

public import Rates.Tournament

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {S ρ R : ℝ}
    {A : Finset X} {B : Finset Y} {E : X × Y → ℝ}

structure Range (R S ρ : ℝ) : Prop where
  big : 1 < R
  small : 1 ≤ S
  factor : 1 ≤ ρ
  expand : R = S * ρ
  room : ρ^100 ≤ R

variable (r : Range R S ρ)
include r
theorem Range.rpos : 0 < R := zero_lt_one.trans r.big
theorem Range.spos : 0 < S := zero_lt_one.trans_le r.small
theorem Range.ppos : 0 < ρ := zero_lt_one.trans_le r.factor

omit [Fintype X] [Fintype Y] in
theorem Range.bound (hP : qty A * qty B ≤ R^6 * ρ^8)
    (hn : ∀ u ∈ A ×ˢ B, 0 ≤ E u)
    (hE : ∑ u ∈ A ×ˢ B, E u ≤ qty A * qty B)
    (F : Finset (Fin 5 → X × Y))
    (hi : ∀ i, Set.InjOn (fun v : Fin 5 → X × Y => v i) F)
    (hv : ∀ v ∈ F, (∀ i, v i ∈ A ×ˢ B) ∧
      ∀ i j, i < j → S^2 ≤ E ((v i).1,(v j).2)) :
    qty F * ρ ≤ qty A * qty B := by
  by_contra! h
  have hf := qty_pos.mp (pos_of_mul_pos_left
    ((mul_nonneg (qty_nn A) (qty_nn B)).trans_lt h) r.ppos.le)
  let : Nonempty ↥F := hf.to_subtype
  let a (i : Fin 5) (v : F) := (v.val i).1
  let b (i : Fin 5) (v : F) := (v.val i).2
  let X' (i : Fin 5) := Setoid.ker (a i)
  let Y' (i : Fin 5) := Setoid.ker (b i)
  have ha i (v : F) : a i v ∈ A := (Finset.mem_product.mp ((hv v v.property).1 i)).1
  have hb i (v : F) : b i v ∈ B := (Finset.mem_product.mp ((hv v v.property).1 i)).2
  have hA := qty_pos.mpr (show A.Nonempty from ⟨_,ha 0 (Classical.arbitrary _)⟩)
  have hB := qty_pos.mpr (show B.Nonempty from ⟨_,hb 0 (Classical.arbitrary _)⟩)
  have hR := r.rpos
  have hp := r.ppos
  have hs := r.spos
  have hpatt : Pattern X' Y' (log (qty A)) (log (qty B)) (2*log S) (log ρ) := by
    refine ⟨fun i => entropy_bound (ha i),fun i => entropy_bound (hb i),?_,?_⟩
    · intro i
      have he : X' i ⊓ Y' i = ⊥ := by
        apply bot_unique
        intro v w e
        exact Subtype.ext (hi i v.property w.property (Prod.ext e.1 e.2))
      rw [he,H_bot,Fintype.card_coe,sub_le_iff_le_add,← log_mul hA.ne' hB.ne',
        ← log_mul (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hf).ne') hp.ne']
      exact log_le_log (mul_pos hA hB) h.le
    intro i j hij
    let Z := (A ×ˢ B).filter fun u => S^2 ≤ E u
    have hz (v : F) : (a i v,b j v) ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha i v,hb j v⟩,(hv v v.property).2 i j hij⟩
    have hz' := qty_pos.mpr (show Z.Nonempty from ⟨_,hz (Classical.arbitrary _)⟩)
    have hl : qty Z * S^2 ≤ qty A * qty B :=
      (qty_markov hn (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2)).trans hE
    rw [show X' i ⊓ Y' j = Setoid.ker (fun u => (a i u,b j u)) from (ker_pair _ _).symm]
    apply (entropy_bound hz).trans
    have hu := log_le_log (mul_pos hz' (sq_pos_of_pos hs)) hl
    rw [log_mul hz'.ne' (by positivity),log_mul hA.ne' hB.ne',log_pow] at hu
    change log (qty Z) ≤ _
    norm_num at hu
    linarith
  have hx := hpatt.five
  have hy := log_le_log (mul_pos hA hB) hP
  have hz := log_le_log (pow_pos hp 100) r.room
  have hg := log_pos r.big
  rw [log_mul hA.ne' hB.ne',log_mul (by positivity) (by positivity),log_pow,log_pow] at hy
  rw [log_pow] at hz
  rw [r.expand,log_mul hs.ne' hp.ne'] at hz hg hy
  norm_num at hy hz
  linarith only [hx,hy,hz,hg]

theorem Range.remove (hP : qty A * qty B ≤ R^6 * ρ^8)
    (hn : ∀ u ∈ A ×ˢ B, 0 ≤ E u)
    (hE : ∑ u ∈ A ×ˢ B, E u ≤ qty A * qty B) :
    ∃ D ⊆ A ×ˢ B, qty D * ρ ≤ 5 * qty A * qty B ∧
      ∀ T ⊆ A ×ˢ B, (∀ u ∈ T, u ∉ D) →
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v →
          S^2 ≤ E (u.1,v.2) ∨ S^2 ≤ E (v.1,u.2)) → T.card ≤ 15 := by
  obtain ⟨F,D,hi,hv,hd,hq,he⟩ := remove_lists
    (fun u v : X × Y => S^2 ≤ E (u.1,v.2)) (A ×ˢ B)
  refine ⟨D,hd,?_,he⟩
  linarith only [mul_le_mul_of_nonneg_right hq r.ppos.le,r.bound hP hn hE F hi hv]

end ThreeSensors.Cross

end
