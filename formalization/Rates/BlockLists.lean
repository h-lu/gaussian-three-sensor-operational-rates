module

public import Rates.TwoLists

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {X Y Z : Type} {m d k : ℕ} (P : Board X Y Z m d k)

@[instance_reducible] def cells (n : ℕ) := Setoid.ker (P.block n)
@[instance_reducible] def labels := Setoid.ker P.label

def countLog (m j : ℕ) : ℝ := (((j:ℝ)+3)*m*2) * log 2

theorem block_list {T : Finset (Point X Y Z)} {n j : ℕ}
    (u : Point X Y Z) (hd : Distinct (P.cells n) T)
    (ha : ∀ p ∈ T, ‖P.a p.1.1 - P.a u.1.1‖ ≤ 2^j * (2:ℝ)^n)
    (hb : ∀ p ∈ T, ‖P.b p.1.2 - P.b u.1.2‖ ≤ 2^j * (2:ℝ)^n) :
    qty T ≤ exp (countLog m j) := by
  let f (p) := ((P.block n p).1 - (P.block n u).1,(P.block n p).2 - (P.block n u).2)
  have h (p) (hp : p ∈ T) : f p ∈ box m (j+1) ×ˢ box m (j+1) :=
    Finset.mem_product.mpr ⟨near_code (ha p hp),near_code (hb p hp)⟩
  have hf : Set.InjOn f T := by
    intro p hp t ht he
    simp only [f,Prod.mk.injEq,sub_left_inj] at he
    exact hd p hp t ht (Prod.ext he.1 he.2 : P.block n p = P.block n t)
  apply (qty_inj f h hf).trans
  rw [qty_mul]
  have hv : qty (box m (j+1)) ≤ (2:ℝ)^((j+1+2)*m) := by
    unfold qty
    exact_mod_cast card_box _ _
  refine (mul_self_le_mul_self (qty_nn _) hv).trans_eq ?_
  rw [← pow_add,countLog,show ((j:ℝ)+3)*m*2 = ↑((j+1+2)*m+(j+1+2)*m) by push_cast;ring,
    ← log_pow,exp_log (by positivity)]

variable [Fintype X] [Fintype Y] [Fintype Z] {n l : ℕ}

theorem coarse_list (p : Point X Y Z) {T : Finset (Point X Y Z)}
    (ht : T ⊆ cell (P.cells n ⊓ P.labels) p) (hd : Distinct (P.cells l) T) :
    qty T ≤ exp (countLog m n) := by
  have hh (t) (h : t ∈ T) : P.block n t = P.block n p :=
    (show P.block n p = P.block n t from ((mem_cell _).mp (ht h)).1).symm
  have hl : (2:ℝ)^n ≤ 2^n * 2^l :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  exact P.block_list p hd (fun t h => (near_bin n (congrArg Prod.fst (hh t h))).trans hl)
    (fun t h => (near_bin n (congrArg Prod.snd (hh t h))).trans hl)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem fine_list {T : Finset (Point X Y Z)}
    (ht : ∀ p ∈ T, ∀ t ∈ T, P.label p = P.label t) (hd : Distinct (P.cells l) T)
    (hs : ∀ U ⊆ T, P.Few ((2:ℝ)^l) U) : qty T ≤ exp (log 15 + countLog m 1) := by
  rw [exp_add,exp_log (by norm_num)]
  let near := fun p t : Point X Y Z => ‖P.a p.1.1 - P.a t.1.1‖ ≤ 2*2^l
  refine bounded_neighbors near (fun x => by simp [near])
    (fun x y h => by unfold near at *;rwa [norm_sub_rev]) ?_ (exp_pos _).le ?_
  · intro U hu h
    exact hs U hu (fun x hx y hy => ht _ (hu hx) _ (hu hy))
      (fun x hx y hy he => lt_of_not_ge (h _ hx _ hy he))
  intro u hu
  have hh (p) (hp : p ∈ T.filter (near u)) : ‖P.a p.1.1 - P.a u.1.1‖ ≤ 2^1 * (2:ℝ)^l := by
    rw [norm_sub_rev,pow_one]
    exact (Finset.mem_filter.mp hp).2
  have sub := Finset.filter_subset (near u) T
  refine P.block_list u (fun p hp t ht => hd p (sub hp) t (sub ht)) hh ?_
  intro p hp
  have he : P.diff p.1 = P.diff u.1 := congrArg Prod.fst (congrArg Prod.snd (ht p (sub hp) u hu))
  have he' : P.b p.1.2 - P.b u.1.2 = P.a p.1.1 - P.a u.1.1 := by
    unfold diff at he
    linear_combination (norm := abel) -he
  rw [he']
  exact hh p hp

end ThreeSensors.Cross.Board

end
