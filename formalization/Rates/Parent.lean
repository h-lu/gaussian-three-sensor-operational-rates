module

public import Rates.Bins

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)

def block (n : ℕ) (p : Point X Y Z) := (bin n (P.a p.1.1),bin n (P.b p.1.2))

variable [Fintype Z] {n g : ℕ} {A : Finset X} {B : Finset Y}

theorem entries_count {x₀ y₀ : Coords m}
    (hx : ∀ x ∈ A, ‖P.a x - x₀‖ ≤ 2^n) (hy : ∀ y ∈ B, ‖P.b y - y₀‖ ≤ 2^n)
    (hi : integral (x₀+y₀)) :
    qty ((pool A B Z).image P.entry) ≤ (2:ℝ)^(3*m) * ((2:ℝ)^n)^m * qty (Finset.univ : Finset Z) := by
  let I := (pool A B Z).image P.entry
  let f := fun v : Entry m Z => (Quantize.round (v.1 - (x₀+y₀)),v.2)
  have h₁ (v) (hv : v ∈ I) : integral (v.1 - (x₀+y₀)) := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact ((P.intA _).add (P.intB _)).sub hi
  have he : Set.InjOn f I := by
    intro v hv u hu h
    have hh : real (Quantize.round (v.1 - (x₀+y₀))) = real (Quantize.round (u.1 - (x₀+y₀))) :=
      congrArg real (congrArg Prod.fst h)
    rw [(h₁ v hv).eq,(h₁ u hu).eq,sub_left_inj] at hh
    have hu' : v.2 = u.2 := congrArg (@Prod.snd (IntegerPoint m) Z) h
    exact Prod.ext hh hu'
  have hf (v) (hv : v ∈ I) : f v ∈ box m (n+1) ×ˢ (Finset.univ : Finset Z) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_product.mp hp).1
    refine Finset.mem_product.mpr ⟨round_box ?_,Finset.mem_univ _⟩
    change ‖P.a p.1.1 + P.b p.1.2 - (x₀+y₀)‖ ≤ 2^(n+1)
    rw [add_sub_add_comm,pow_succ,mul_two]
    exact norm_add_le_of_le (hx _ ha) (hy _ hb)
  apply (qty_inj f hf he).trans
  rw [qty_mul]
  apply mul_le_mul_of_nonneg_right _ (qty_nn _)
  have hh : qty (box m (n+1)) ≤ (2:ℝ)^((n+1+2)*m) := by unfold qty;exact_mod_cast card_box _ _
  exact hh.trans_eq (by rw [show (n+1+2)*m = 3*m+n*m by ring,pow_add,pow_mul 2 n])

variable {b : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {Q : Board (Axis m b I) (Axis m b J) Z m d k}

theorem dyadic_parent (ha : Q.a = val) (hb : Q.b = val)
    (ht : ∀ z, ‖Q.tail z‖ * 2 ≤ 2^g * ‖z‖) (hn : n ≤ b)
    (x : Axis m b I) (y : Axis m b J) :
    Nonempty (Q.Parent (part Finset.univ (bin n ∘ Q.a) (bin n (Q.a x)))
      (part Finset.univ (bin n ∘ Q.b) (bin n (Q.b y))) n g) := by
  let A := part Finset.univ (bin n ∘ Q.a) (bin n (Q.a x))
  let B := part Finset.univ (bin n ∘ Q.b) (bin n (Q.b y))
  have hx (u) (hu : u ∈ A) : ‖Q.a u - Q.a x‖ ≤ 2^n := near_bin n (mem_part.mp hu).2
  have hy (v) (hv : v ∈ B) : ‖Q.b v - Q.b y‖ ≤ 2^n := near_bin n (mem_part.mp hv).2
  refine ⟨⟨Fintype.card I,Fintype.card J,by positivity,by positivity,?_,?_,?_,Q.a x - Q.b y,?_,
    Q.entries_count hx hy ((Q.intA _).add (Q.intB _))⟩⟩
  · rw [ha];exact bin_count hn x
  · rw [hb];exact bin_count hn y
  · rw [hb];exact val_mult _
  intro p hp
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_product.mp hp).1
  have hh := ht (Q.diff p.1 - (Q.a x - Q.b y))
  have he : ‖Q.diff p.1 - (Q.a x - Q.b y)‖ ≤ 2^n + 2^n := by
    rw [diff,sub_sub_sub_comm]
    exact norm_sub_le_of_le (hx _ hu) (hy _ hv)
  rw [pow_add]
  linarith only [hh,mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ)≤2^g)]

structure Filled (Q : Board (Axis m b I) (Axis m b J) Z m d k) (g : ℕ) : Prop where
  a : Q.a = val
  bval : Q.b = val
  size : ∀ z, ‖Q.tail z‖ * 2 ≤ 2^g * ‖z‖

variable [Nonempty Z] {ρ S : ℝ}

theorem Filled.each (hf : Q.Filled g) (hn : n ≤ b) (r : Range ((2:ℝ)^n) S ρ)
    (hdim : m+k ≤ 8) (j : IntegerPoint m × IntegerPoint m) :
    let U := part Finset.univ (Q.block n) j
    ∃ D ⊆ U, qty D * ρ ≤ fee m d k g * qty U + 4*ρ*(∑ p ∈ U, Q.loss p) ∧
      ∀ L ⊆ U, (∀ p ∈ L, p ∉ D) → Q.Few S L := by
  let U := part Finset.univ (Q.block n) j
  by_cases hu : U.Nonempty
  · obtain ⟨p,hp⟩ := hu
    obtain ⟨C⟩ := dyadic_parent hf.a hf.bval hf.size hn p.1.1 p.1.2
    have he : U = pool (part Finset.univ (bin n ∘ Q.a) (bin n (Q.a p.1.1)))
        (part Finset.univ (bin n ∘ Q.b) (bin n (Q.b p.1.2))) Z := by
      unfold U
      rw [← (mem_part.mp hp).2]
      ext t
      simp [pool,block]
    dsimp only
    rw [show part Finset.univ (Q.block n) j = _ from he]
    exact Q.remove r hdim C
  have he : part Finset.univ (Q.block n) j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
  dsimp only
  rw [he]
  refine ⟨∅,Finset.Subset.refl _,by simp,fun L hL _ _ _ => ?_⟩
  simp [Finset.subset_empty.mp hL]

theorem Filled.remove (hf : Q.Filled g) (hn : n ≤ b) (r : Range ((2:ℝ)^n) S ρ)
    (hdim : m+k ≤ 8) :
    ∃ D, qty D * ρ ≤ fee m d k g * qty (Finset.univ : Finset (Point (Axis m b I) (Axis m b J) Z)) + 4*ρ*(∑ p, Q.loss p) ∧
      ∀ p, ∀ L ⊆ part Finset.univ (Q.block n) (Q.block n p), (∀ p ∈ L, p ∉ D) → Q.Few S L := by
  let T := Finset.univ.image (Q.block n)
  have ht (p) (_ : p ∈ Finset.univ) : Q.block n p ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨D,_,hd,h⟩ := glue (S:=Finset.univ) (Q.block n) T (Q.Few S)
    (b:=fun j => fee m d k g * qty (part Finset.univ (Q.block n) j) +
      4*ρ*(∑ p ∈ part Finset.univ (Q.block n) j, Q.loss p))
    r.ppos.le (hf.each hn r hdim)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,qty_parts ht,sum_parts Q.loss ht] at hd
  exact ⟨D,hd,fun p => h _ (ht p (Finset.mem_univ _))⟩


end ThreeSensors.Cross.Board

end
