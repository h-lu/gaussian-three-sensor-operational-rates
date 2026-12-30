module

public import Rates.Moments

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



def repeats {m : ℕ} (p : Row) (a : Fin m → ℤ) : Rows m :=
  fun i => (a i * p.1, a i * p.2)

theorem repeats_mag {m : ℕ} (p : Row) (a : Fin m → ℤ) (i : Fin m) :
    mag (repeats p a i) = (a i).natAbs * mag p := by
  simp [mag,repeats,Int.natAbs_mul,Nat.mul_max_mul_left]

variable {m L : ℕ} {v : Rows m}

theorem common_direction (hv : v ≠ 0) (hr : minors v = 0) :
    ∃ (p : Row) (a : Fin m → ℤ), 0 < mag p ∧ v = repeats p a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let x := (v i).1
  let y := (v i).2
  have hg : (↑(Int.gcd x y) : ℤ) ≠ 0 := by
    intro he
    have ha := Int.gcd_dvd_left x y
    have hb := Int.gcd_dvd_right x y
    rw [he,zero_dvd_iff] at ha hb
    exact hi (Prod.ext ha hb)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  let c := Int.gcdA x y
  let d := Int.gcdB x y
  have hc : a*c + b*d = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_add,← mul_assoc,← mul_assoc,← ha,← hb,mul_one]
    exact (Int.gcd_eq_gcd_ab x y).symm
  have hl (j) : a * (v j).2 = b * (v j).1 := by
    apply mul_left_cancel₀ hg
    rw [← mul_assoc,← mul_assoc,← ha,← hb]
    exact sub_eq_zero.mp (minors_eq_zero.mp hr i j)
  refine ⟨(a,b),fun j => (v j).1*c + (v j).2*d,?_,?_⟩
  · by_contra! h
    simp [mag] at h
    simp [h] at hc
  funext j
  have h₁ := congrArg (· * (v j).1) hc
  have h₂ := congrArg (· * (v j).2) hc
  simp only [repeats,Prod.ext_iff]
  constructor
  · linarith [congrArg (· * d) (hl j)]
  · linarith [congrArg (· * c) (hl j)]

def multiples (m L h : ℕ) : Finset (Rows m) :=
  (tile h ×ˢ Fintype.piFinset (fun _ : Fin m => band (L/h))).image
    (fun p => repeats p.1 p.2)

theorem covered (hv : v ≠ 0) (hr : minors v = 0) (hs : entries v ≤ L) :
    ∃ h ∈ Finset.Ico 1 (L+1), v ∈ multiples m L h := by
  obtain ⟨p,a,hp,rfl⟩ := common_direction hv hr
  have hb (j) : (a j).natAbs * mag p ≤ L :=
    (repeats_mag p a j).symm.le.trans ((mag_le _ _).trans hs)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hai : a i ≠ 0 := fun he => hi (by simp [repeats,he])
  have hpi : mag p ≤ L :=
    (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hai)).trans (hb i)
  refine ⟨mag p,Finset.mem_Ico.mpr ⟨hp,Nat.lt_succ_of_le hpi⟩,
    Finset.mem_image.mpr ⟨(p,a),Finset.mem_product.mpr ⟨mem_tile.mpr le_rfl,?_⟩,rfl⟩⟩
  exact Fintype.mem_piFinset.mpr fun i => mem_band.mpr ((Nat.le_div_iff_mul_le hp).mpr (hb i))

theorem multiples_count (hm : 4 ≤ m) {h : ℕ} (hh : h ∈ Finset.Ico 1 (L+1)) :
    (multiples m L h).card * h^2 ≤ 9 * (3*L)^m := by
  obtain ⟨hp,hL⟩ := Finset.mem_Ico.mp hh
  have hi : h ≤ L := Nat.le_of_lt_succ hL
  have hq : 0 < L/h := Nat.div_pos hi hp
  apply (Nat.mul_le_mul_right _ Finset.card_image_le).trans
  rw [Finset.card_product,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_tile hp)
    (Nat.pow_le_pow_left (card_band hq) m))).trans ?_
  calc
    _ = 9 * ((3*(L/h))^m * h^4) := by ring
    _ ≤ 9 * ((3*(L/h))^m * h^m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hp hm))
    _ ≤ _ := by
      rw [← mul_pow,mul_assoc 3]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _)

theorem rank_one_count (hm : 4 ≤ m) (S : Finset (Rows m))
    (h : ∀ v ∈ S, v ≠ 0 ∧ minors v = 0 ∧ entries v ≤ L) :
    S.card ≤ 18 * (3*L)^m := by
  have hu : S ⊆ (Finset.Ico 1 (L+1)).biUnion (multiples m L) := by
    intro v hv
    obtain ⟨hn,hr,hs⟩ := h v hv
    exact Finset.mem_biUnion.mpr (covered hn hr hs)
  refine (Finset.card_le_card hu).trans (Finset.card_biUnion_le.trans ?_)
  rw [show 18 * (3*L)^m = 2 * (9 * (3*L)^m) by ring]
  exact nat_square_sum fun _ => multiples_count hm

def ratio (L : ℕ) (v : Rows m) : ℕ := L / entries v

theorem one_moment {e : ℕ} (hm : 2*e+2 ≤ m) (hm' : 4 ≤ m) (S : Finset (Rows m))
    (h : ∀ v ∈ S, v ≠ 0 ∧ minors v = 0 ∧ entries v ≤ L) :
    ∑ v ∈ S, ratio L v ^ (2*e) ≤ 2 * (18 * (3*L)^m) := by
  apply moment S (ratio L) _ (T:=L)
  · intro v hv
    obtain ⟨hn,_,hs⟩ := h v hv
    exact ⟨Nat.div_pos hs (Nat.pos_of_ne_zero (mt entries_eq_zero.mp hn)),Nat.div_le_self _ _⟩
  intro j hj
  have hp := (Finset.mem_Ico.mp hj).1
  have hc := rank_one_count (L:=L/j) hm' (S.filter fun v => ratio L v = j) (by
    intro v hv
    obtain ⟨hv',hj'⟩ := Finset.mem_filter.mp hv
    rw [← hj'] at hp ⊢
    exact ⟨(h v hv').1,(h v hv').2.1,
      (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_div_le _ _)⟩)
  refine (Nat.mul_le_mul hc (Nat.pow_le_pow_right hp hm)).trans ?_
  rw [mul_assoc,← mul_pow,mul_assoc 3]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.div_mul_le_self _ _)) _)

end ThreeSensors.Arrays

end
