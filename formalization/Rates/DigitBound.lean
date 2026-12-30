module

public import Rates.DigitModify

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor.Channels


open Projection MeasureTheory
variable {M : Model} {q : ℚ} {r : ℕ} {C : M.CycleFactor q r} (U : C.Channels)


open Packing
variable [NeZero r]

def TightAt (B : ℕ) (x y : M.X) :=
  ∃ p : ℕ, 4*B < p ∧ demand (atLast B p (U.input x)) = demand (atLast B p (U.input y))

theorem precision :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ B : ℕ, 0 < B → ∀ x y : M.X,
    Same B (U.input x) (U.input y) →
    (B:ℝ)^r * ‖(C.residual 0).F (U.change B x y)‖ ≤ ε →
    (B:ℝ)^r * ‖M.F x - M.F y‖ ≤ K*B ∧
    (U.TightAt B x y → (B:ℝ)^r * ‖M.F x - M.F y‖ ≤ K) := by
  obtain ⟨T,hT,ht⟩ := upper_linear (C.restore 0)
  obtain ⟨P,hP,hp⟩ := upper_linear C.proj
  obtain ⟨S,hS,hs⟩ := upper_linear C.embed
  let ε := (8*P*T)⁻¹
  have hε : 0 < ε := by unfold ε;positivity
  refine ⟨ε,T*ε+S*2,hε,by positivity,?_⟩
  intro B hB x y h hr
  have hb : (0:ℝ) < B := by positivity
  have hv : (B:ℝ)^r * ‖M.F (U.change B x y)‖ ≤ T*ε := by
    rw [← U.restored]
    refine (mul_le_mul_of_nonneg_left (ht _) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hr hT.le
  have hm : Matched B (U.input x) (U.input y) := by
    apply exact_match hB
    rw [← U.projected]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hp _) (by positivity)) ?_
    rw [mul_assoc,mul_left_comm ((B:ℝ)^r)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv hP.le) (by norm_num : (0:ℝ) ≤ 4)) ?_
    unfold ε
    field_simp
    nlinarith
  have he := h.coarse hB hm
  let w := demand (U.input x) - demand (U.input y)
  have hf : M.F x - M.F y = M.F (U.change B x y) + C.embed w := by
    rw [U.value,hm.stored_eq,sub_self,zero_sub,map_neg]
    unfold w
    abel
  have hh : (B:ℝ)^r * ‖M.F x - M.F y‖ ≤ T*ε + S*((B:ℝ)^r * ‖w‖) := by
    rw [hf]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (hs _)))
      (by positivity)).trans ?_
    rw [mul_add,mul_left_comm _ S]
    exact add_le_add hv le_rfl
  constructor
  · have he' : (B:ℝ)^r * ‖w‖ ≤ B*2 := by
      have hz : r-1+1 = r := Nat.sub_add_cancel (NeZero.pos r)
      have hc := mul_le_mul_of_nonneg_left (close_at he) hb.le
      rw [← mul_assoc,← pow_succ',hz] at hc
      exact hc
    have h₁ : T*ε ≤ T*ε*B :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hB)
    linarith only [hh,h₁,mul_le_mul_of_nonneg_left he' hS.le]
  rintro ⟨p,hp',h₀⟩
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (close_at (last_exact hB (NeZero.pos r) hp' he h₀)) hS.le))

theorem window {a : Triple} (hf : (C.residual 0).Flexible a) :
    ∃ H K : ℝ, 0 < K ∧ ∀ b : ℕ, ∃ L : M.Codes, M.Budget L (linearBudget a (↑(b*r):ℝ) H) ∧
    ∀ x y : M.X, M.report L x = M.report L y → Same (2^b) (U.input x) (U.input y) →
      (2:ℝ)^(b*r) * ‖M.F x - M.F y‖ ≤ K*2^b ∧
      (U.TightAt (2^b) x y → (2:ℝ)^(b*r) * ‖M.F x - M.F y‖ ≤ K) := by
  obtain ⟨D,hD⟩ := U.bounded_modification
  obtain ⟨ε,K,hε,hK,h⟩ := U.precision
  obtain ⟨H,_,hH⟩ := hf D ε hε
  refine ⟨H,K,hK,fun b => ?_⟩
  obtain ⟨G,hG⟩ := hD (2^b) (by positivity)
  let A : (C.residual 0).Modification D := ⟨G.g,G.meas,G.size⟩
  obtain ⟨L,hL,hl⟩ := hH (b*r) A
  refine ⟨L,⟨hL.1,hL.2⟩,fun x y he hs => ?_⟩
  have hr := hl x y he (U.change (2^b) x y) fun i => by
    change M.reading i _ = G.g i _ - G.g i _
    rw [hG];exact U.readings hs i
  have hh := h (2^b) (by positivity) x y hs
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul] at hh
  exact hh hr

end ThreeSensors.Model.CycleFactor.Channels

end
