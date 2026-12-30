module

public import Rates.RankOneCount

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



variable {m L j : ℕ}

def pairs (L j : ℕ) : Finset (Row × Row) :=
  ((tile L) ×ˢ (tile L)).filter fun p => j^2 * (wedge p.1 p.2).natAbs ≤ 2*L^2

theorem short_last (hL : 0 < L) {a b c d t : ℤ} (ha : 2*L < j * a.natAbs)
    (hd : j^2 * (a*d-b*c).natAbs ≤ 2*L^2)
    (ht : j^2 * (a*t-b*c).natAbs ≤ 2*L^2) : (d-t).natAbs * j ≤ 2*L := by
  apply Nat.le_of_mul_le_mul_left (c:=2*L) _ (by omega)
  calc
    _ ≤ j * a.natAbs * ((d-t).natAbs * j) := Nat.mul_le_mul_right _ ha.le
    _ = j^2 * ((a*d-b*c)-(a*t-b*c)).natAbs := by
      rw [show a*d-b*c-(a*t-b*c) = a*(d-t) by ring,Int.natAbs_mul]
      ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)).trans
      rw [mul_add]
      linarith

theorem pairs_count (hL : 0 < L) (hj : 1 ≤ j) (hj' : j ≤ 2*L) :
    (pairs L j).card * j ≤ 324*L^4 := by
  have hb (a b c : ℤ) : ∃ t : ℤ, ∀ d : ℤ, 2*L < j * a.natAbs →
      j^2 * (a*d-b*c).natAbs ≤ 2*L^2 → (d-t).natAbs * j ≤ 2*L := by
    by_cases h : ∃ t : ℤ, j^2 * (a*t-b*c).natAbs ≤ 2*L^2
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,fun _ ha hd => short_last hL ha hd ht⟩
    exact ⟨0,fun d _ hd => (h ⟨d,hd⟩).elim⟩
  choose t ht using hb
  let code (p : Row × Row) : Bool × ℤ × Row × ℤ :=
    if p.1.1.natAbs * j ≤ 2*L then (false,p.1.2,p.2,p.1.1)
    else (true,p.2.1,p.1,p.2.2 - t p.1.1 p.1.2 p.2.1)
  let T := (Finset.univ : Finset Bool) ×ˢ band L ×ˢ tile L ×ˢ band (2*L/j)
  have h : (pairs L j).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn code ?_ ?_
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
      obtain ⟨h,hw⟩ := Finset.mem_filter.mp hp
      simp only [Finset.mem_product,mem_tile,mag,max_le_iff] at h
      simp only [T,code,Finset.mem_coe,Finset.mem_product,mem_tile,mem_band,
        Finset.mem_univ,true_and,mag,max_le_iff]
      split
      · exact ⟨h.1.2,h.2,(Nat.le_div_iff_mul_le hj).mpr (by assumption)⟩
      · rename_i ha
        rw [mul_comm] at ha
        exact ⟨h.2.1,h.1,(Nat.le_div_iff_mul_le hj).mpr (ht a b c d (lt_of_not_ge ha) hw)⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ _ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ _ he
      simp only [code] at he
      split at he <;> split at he <;> simp_all only [Prod.mk.injEq,Bool.false_eq_true,
        Bool.true_eq_false,false_and,true_and]
      grind
  have hT : T.card ≤ 2 * (3*L * ((3*L)^2 * (3*(2*L/j)))) := by
    simp only [T,Finset.card_product,Finset.card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_band hL)
      (Nat.mul_le_mul (card_tile hL) (card_band (Nat.div_pos hj' hj))))
  refine (Nat.mul_le_mul_right _ (h.trans hT)).trans ?_
  calc
    _ = 162 * L^3 * (2*L/j*j) := by ring
    _ ≤ 162 * L^3 * (2*L) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

def pRatio (L : ℕ) (v : Rows m) : ℕ := Nat.sqrt (2*L^2/minors v)

theorem pRatio_prop {v : Rows m} (hp : 0 < minors v) (he : entries v ≤ L) :
    1 ≤ pRatio L v ∧ pRatio L v ≤ 2*L ∧
    pRatio L v ^ 2 * minors v ≤ 2*L^2 ∧ L^2 ≤ (2*pRatio L v)^2 * minors v := by
  have h₁ : 1 ≤ pRatio L v :=
    Nat.le_sqrt.mpr (Nat.div_pos (minors_bound he) hp)
  have h₂ : pRatio L v ^ 2 * minors v ≤ 2*L^2 :=
    (Nat.le_div_iff_mul_le hp).mp (by rw [sq];exact Nat.sqrt_le _)
  have h₃ : pRatio L v ^ 2 ≤ 2*L^2 := (Nat.le_mul_of_pos_right _ hp).trans h₂
  refine ⟨h₁,by nlinarith,h₂,?_⟩
  have h₄ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_sqrt (2*L^2/minors v))
  have h₅ : (pRatio L v).succ ≤ 2*pRatio L v := by omega
  exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans <| h₄.le.trans
    (Nat.mul_le_mul_right _ (by rw [sq (2 * pRatio L v)];exact Nat.mul_le_mul h₅ h₅))


theorem full_count (hL : 0 < L) (hj : 1 ≤ j) (hj' : j ≤ 2*L) (S : Finset (Rows (m+m)))
    (h : ∀ v ∈ S, entries v ≤ L ∧ j^2 * minors v ≤ 2*L^2) :
    S.card * j^m ≤ (324*L^4)^m := by
  let pairUp (v : Rows (m+m)) (i : Fin m) := (v (i.castAdd m),v (i.natAdd m))
  have hc : S.card ≤ (Fintype.piFinset fun _ : Fin m => pairs L j).card := by
    refine Finset.card_le_card_of_injOn pairUp ?_ ?_
    · intro v hv
      obtain ⟨he,ht⟩ := h v hv
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨mem_tile.mpr (entries_le.mp he _),
          mem_tile.mpr (entries_le.mp he _)⟩,?_⟩
      exact (Nat.mul_le_mul_left _ (wedge_le v _ _)).trans ht
    · intro v _ w _ he
      funext i
      refine Fin.addCases (fun k => congrArg Prod.fst (congrFun he k))
        (fun k => congrArg Prod.snd (congrFun he k)) i
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (pairs_count hL hj hj') _

theorem two_moment {e : ℕ} (hm : 2*e+2 ≤ m) (hL : 0 < L) (S : Finset (Rows (m+m)))
    (h : ∀ v ∈ S, 0 < minors v ∧ entries v ≤ L) :
    ∑ v ∈ S, pRatio L v ^ (2*e) ≤ 2 * (324 * L^4)^m := by
  apply moment S (pRatio L) _ (T:=2*L)
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := pRatio_prop (h v hv).1 (h v hv).2
    exact ⟨h₁,h₂⟩
  intro j hj
  obtain ⟨hp,hq⟩ := Finset.mem_Ico.mp hj
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hm)).trans
    (full_count hL hp (Nat.le_of_lt_succ hq) _ ?_)
  intro v hv
  obtain ⟨hv',hj'⟩ := Finset.mem_filter.mp hv
  rw [← hj']
  exact ⟨(h v hv').2,(pRatio_prop (h v hv').1 (h v hv').2).2.2.1⟩


end ThreeSensors.Arrays

end
