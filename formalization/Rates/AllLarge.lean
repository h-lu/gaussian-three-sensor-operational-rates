module

public import Rates.AllSmall

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)
variable [Fintype Z] [Nonempty Z] {A : Finset X} {B : Finset Y} {S : ℝ}


def pool (A : Finset X) (B : Finset Y) (Z : Type) [Fintype Z] : Finset (Point X Y Z) :=
  (A ×ˢ B) ×ˢ Finset.univ

structure Parent (P : Board X Y Z m d k) (A : Finset X) (B : Finset Y) (n g : ℕ) where
  T₁ : ℝ
  T₂ : ℝ
  first : 0 ≤ T₁
  second : 0 ≤ T₂
  left : qty A = ((2:ℝ)^n)^m * T₁
  right : qty B = ((2:ℝ)^n)^m * T₂
  mult : ∀ v, qty (part B P.b v) ≤ T₂
  center : Coords m
  size : ∀ p ∈ pool A B Z, ‖P.tail (P.diff p.1 - center)‖ ≤ 2^(n+g)
  entries : qty ((pool A B Z).image P.entry) ≤ (2:ℝ)^(3*m) * ((2:ℝ)^n)^m * qty (Finset.univ : Finset Z)

variable {ρ : ℝ} {n g : ℕ}

def accepted (A : Finset X) (B : Finset Y) (n : ℕ) (ρ : ℝ) : Finset (Point X Y Z) :=
  (pool A B Z).filter fun p => p.1 ∈ P.rect A B ∧ P.big A B ((2:ℝ)^n) ρ (P.sides p.1) ∧
    P.loss p ≤ 1

def largeFee (m d k g : ℕ) := (costTag d k g + 1) * (2:ℝ)^(3*m)

theorem large_remove (r : Range ((2:ℝ)^n) S ρ) (hdim : m+k ≤ 8)
    (C : P.Parent A B n g) :
    ∃ D ⊆ P.accepted A B n ρ, qty D * ρ ≤ largeFee m d k g * qty (pool A B Z) ∧
      ∀ p ∈ P.accepted A B n ρ, ∀ t ∈ P.accepted A B n ρ, p ∉ D → t ∉ D →
        P.label p = P.label t → ‖P.a p.1.1 - P.a t.1.1‖ ≤ 2*S := by
  let W := (pool A B Z).image P.entry
  let U := P.accepted A B n ρ
  let j := fun p : Point X Y Z => P.J (P.entry p)
  have hw (p) (hp : p ∈ U) : P.entry p ∈ W :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  have h (w : Word) := P.large_word (U:=part U j w) (z:=C.center) (w:=w)
    (g:=g) (W:=part W P.J w) r hdim C.first C.second C.left.le C.right.le C.mult (by
      intro p hp
      obtain ⟨hp,hj⟩ := mem_part.mp hp
      obtain ⟨hu,hr,hb,hl⟩ := Finset.mem_filter.mp hp
      exact ⟨hr,mem_part.mpr ⟨hw _ hp,hj⟩,hj,hb,hl,C.size _ hu⟩)
  let F := fun L : Finset (Point X Y Z) => ∀ p ∈ L, ∀ t ∈ L, P.label p = P.label t →
    ‖P.a p.1.1 - P.a t.1.1‖ ≤ 2*S
  obtain ⟨D,hd,hq,he⟩ := glue (S:=U) j (W.image P.J) F
    (b:=fun w => (costTag d k g + 1)*qty (part W P.J w)*((2:ℝ)^n)^m*C.T₁*C.T₂)
    r.ppos.le (by
      intro w
      obtain ⟨D,hd,hq,he⟩ := h w
      exact ⟨D,hd,hq,fun L hl hh p hp t ht => he _ (hl hp) _ (hl ht) (hh p hp) (hh t ht)⟩)
  refine ⟨D,hd,hq.trans ?_,?_⟩
  · rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,
      qty_parts (S:=W) (f:=P.J) (T:=W.image P.J) (fun _ h => Finset.mem_image_of_mem _ h)]
    rw [pool,qty_mul,qty_mul,C.left,C.right,largeFee]
    have hp : 0 ≤ costTag d k g + 1 := by unfold costTag;positivity
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C.entries hp) (by positivity)) C.first)
        C.second) ?_
    exact le_of_eq (by ring)
  intro p hp t ht hp' ht' hl
  have hj : j t = j p := congrArg Prod.snd (congrArg Prod.fst hl.symm)
  apply he (j p) (Finset.mem_image_of_mem _ (hw _ hp)) {p,t} _ _ p (by simp) t (by simp) hl
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact mem_part.mpr ⟨hp,rfl⟩
    rw [Finset.mem_singleton.mp hu]
    exact mem_part.mpr ⟨ht,hj⟩
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact hp'
  rw [Finset.mem_singleton.mp hu]
  exact ht'

end ThreeSensors.Cross.Board

end
