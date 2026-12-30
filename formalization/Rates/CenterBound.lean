module

public import Rates.CenterWords

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Experiment


open Cross FD Real
variable {M : Model} {σ : Equiv.Perm Sensor} {T : M.TestBasis σ} (D : T.Scale) (X : T.Experiment)


def level (M : Model) (σ : Equiv.Perm Sensor) :=
  (M.s : ℝ) + ((M.mStar σ:ℝ) + M.relDim σ)

theorem level_eq {q : ℚ} (h : M.Exception q) (hq : harmonic q) :
    level M (harmonicOrder q) = M.b111 M.mIn := by
  have he := M.star_rank (harmonicOrder q)
  rw [M.harmonic_fiber hq] at he
  rw [level,b111,h.inner_eq,h.mu,← Nat.cast_add,he,Nat.cast_add]
  ring

theorem small {q : ℚ} (h : M.chi q ≤ 8) :
    M.mStar (harmonicOrder q) + M.remStar (harmonicOrder q) ≤ 8 := by
  have he := M.j_le_m (harmonicOrder q)
  change 2 * (M.mStar (harmonicOrder q) : ℤ) - M.jStar (harmonicOrder q) ≤ 8 at h
  unfold remStar
  omega

theorem evaluate (K : ℝ) :
    X.paid + K * X.fee =
      avg (fun u => M.objective 1 K X.c X.b (X.run u)) + K * (X.δ + gridFee M.X) := by
  simp only [paid,fee,objective,avg_add,avg_mul]
  ring

include D in
theorem lower (hm : M.Valid) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ X : T.Experiment,
    ((X.l:ℝ)+3)*a*2^X.n ≤ (2:ℝ)^X.b → X.good →
    X.l * log 2 * level M σ ≤ avg (fun u => M.objective 1 K X.c X.b (X.run u)) +
       K * (X.δ + gridFee M.X + (1 + log (2+(X.l:ℝ)))) := by
  obtain ⟨a,K,ha,hk,h⟩ := offset_bound D
  obtain ⟨A,hA,hu⟩ := condition D
  obtain ⟨B,hB,hv⟩ := prior T hm
  refine ⟨a,K+A+B,ha,by positivity,fun X hs hg => ?_⟩
  rw [mul_add (K+A+B) (X.δ + _),← add_assoc,← X.evaluate]
  have hl : (X.l:ℝ) * log 2 * M.s ≤ X.n * log 2 * M.s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr X.hl)
      log_two_pos.le) (Nat.cast_nonneg _)
  have hn : 0 ≤ 1+log (2+(X.l:ℝ)) :=
    add_nonneg zero_le_one (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) X.l]))
  unfold level
  linarith only [h X hs hg,hu X,hv X,hl,mul_nonneg (add_nonneg hA hB) hn]

end ThreeSensors.Model.TestBasis.Experiment

end
