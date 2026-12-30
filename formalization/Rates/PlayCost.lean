module

public import Rates.PlayMarks
public import Rates.Cloud

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Scale


open Cross FD Real
variable {M : Model} {σ : Equiv.Perm Sensor} {T : M.TestBasis σ} (D : T.Scale)


theorem play_loss : ∃ a : ℝ, 0 < a ∧ ∀ b n l : ℕ,
    ((l:ℝ)+3)*a*2^n ≤ (2:ℝ)^b →
    ∀ c s x p, ((l:ℝ)+3)^2 * (D.play c s x n l).loss p ≤
      ((2:ℝ)^b * M.error c (trial T s x n p))^2 := by
  obtain ⟨a,ha,ha'⟩ := upper_linear D.Q
  refine ⟨a,ha,fun b n l hb c s x p => ?_⟩
  rw [Board.loss,D.play_delta,← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [error,norm_sub_rev (c.decode _)]
  refine le_trans (mul_le_mul_of_nonneg_left (ha' _) (by positivity)) ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

def weight (M : Model) (σ : Equiv.Perm Sensor) :=
  log 2 * (2*(M.mStar σ:ℝ) + (M.mulDim σ 0 + (M.mulDim σ 1:ℝ) + M.mulDim σ 2))

theorem weight_nn (M : Model) (σ : Equiv.Perm Sensor) : 0 ≤ weight M σ := by
  have := log_two_pos
  unfold weight
  positivity

set_option maxHeartbeats 500000 in
theorem play_residual :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ b n l : ℕ,
    ((l:ℝ)+3)*a*2^n ≤ (2:ℝ)^b → ∀ c s x,
    (M.mStar σ + M.remStar σ ≤ 8 ∨
      ∀ p : Index M σ l, M.error c (trial T s x n p) ≤ ((2:ℝ)^b)⁻¹) →
    h ⊥ (D.play c s x n l).labels ≤
      K * (1 + log (2+(l:ℝ)) + avg (fun p : Index M σ l => M.penalty c b (trial T s x n p))) := by
  obtain ⟨a,ha,ha'⟩ := D.play_loss
  obtain ⟨g,hg⟩ := D.filled_exists
  obtain ⟨C,hc,h₀,h₁⟩ := Board.allowance (M.mStar σ) (Height M) (M.remStar σ) g
  let D₀ := 4*Board.unitFee (M.mStar σ) + 2*weight M σ
  have hd : 0 ≤ D₀ := by
    have hu := Board.unit_nn (M.mStar σ)
    have hw := weight_nn M σ
    unfold D₀
    positivity
  have hh := log_two_pos
  refine ⟨a,C+log 2+D₀,ha,by positivity,fun b n l hb c s x hcase => ?_⟩
  let P := D.play c s x n l
  let f := fun p : Index M σ l => M.penalty c b (trial T s x n p)
  have hf : 0 ≤ avg f := avg_nonneg fun p => zero_le_one.trans (M.penalty_one _ _ _)
  have hl : 0 ≤ log (2+(l:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) l])
  change h ⊥ P.labels ≤ (C+log 2+D₀)*(1+log (2+(l:ℝ))+avg f)
  rcases hcase with hdim|he
  · have hn := (hg c s x n l).finest hdim hc h₀ h₁
    have hp := P.after_finest
    have hW : log (Fintype.card (Index M σ l)) = l*weight M σ := by
      rw [card_index,weight,mul_assoc]
    change h ⊥ (P.cells 0 ⊓ P.labels) ≤ log 2 + (2*avg P.loss)*log (Fintype.card (Index M σ l)) at hp
    rw [hW] at hp
    have hq : ((l:ℝ)+3)^2 * avg P.loss ≤ avg f := by
      rw [← avg_mul]
      apply avg_mono
      intro p
      refine (ha' b n l hb c s x p).trans ?_
      unfold f penalty
      rw [mul_pow]
      exact le_add_of_nonneg_left (by positivity)
    have hz := avg_nonneg P.loss_nn
    have hq' : (l:ℝ) * avg P.loss ≤ avg f :=
      (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) l]) hz).trans hq
    have hk : h ⊥ P.labels ≤ C*log (2+(l:ℝ))+log 2+D₀*avg f := by
      unfold D₀
      change h (P.cells 0) P.labels ≤ _ at hn
      linarith only [h_triangle ⊥ (P.cells 0) P.labels,hp,hn,
        mul_le_mul_of_nonneg_left hq (Board.unit_nn (M.mStar σ)),
        mul_le_mul_of_nonneg_left hq' (weight_nn M σ)]
    refine hk.trans ?_
    linarith only [hc,hd,mul_nonneg hh.le hl,mul_nonneg hd hl,mul_nonneg hc hf,mul_nonneg hh.le hf]
  have hg' (p) : P.loss p ≤ 1 := by
    have ht : (2:ℝ)^b * M.error c (trial T s x n p) ≤ 1 := by
      simpa only [mul_inv_cancel₀ (by positivity : (2:ℝ)^b ≠ 0)] using
        mul_le_mul_of_nonneg_left (he p) (show 0 ≤ (2:ℝ)^b by positivity)
    have hq := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^b * M.error c (trial T s x n p) by
      unfold error;positivity) ht 2
    refine le_trans (le_mul_of_one_le_left (P.loss_nn p)
        (show 1 ≤ ((l:ℝ)+3)^2 by nlinarith [Nat.cast_nonneg (α:=ℝ) l])) ?_
    exact (ha' b n l hb c s x p).trans (by simpa using hq)
  rw [P.uniform_exact hg']
  positivity

end ThreeSensors.Model.TestBasis.Scale

end
