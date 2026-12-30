module

public import Rates.LogScale

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Experiment


open Cross FD Real Empirical MeasureTheory ProbabilityTheory Filter
variable {M : Model} {σ : Equiv.Perm Sensor} (T : M.TestBasis σ) (hm : M.Valid)


theorem shrink {b l L R : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l) (hl' : l ≤ b)
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    l*L - 2*L - R ≤ (1-(2+b)⁻¹)^2 * (l*L - R) := by
  let δ := (2+b)⁻¹
  have hd : 0 < δ := by unfold δ;positivity
  have hu : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hv : δ*l ≤ 1 := (inv_mul_le_iff₀ (by linarith : 0 < 2+b)).mpr (by linarith)
  have hw : (1-δ)^2 ≤ 1 := by nlinarith
  change _ ≤ (1-δ)^2 * _
  linarith only [mul_le_mul_of_nonneg_right hv hL,mul_le_mul_of_nonneg_right hw hR,
    mul_nonneg (sq_nonneg δ) (mul_nonneg hl hL)]

def charge (W L K C I : ℝ) :=
  (W*L+2*L+K*(C+1+log 2)+K*I) / log 2

theorem absorb {b l L K W C I P : ℝ} (hl : 0 ≤ l) (hl' : l ≤ b)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hd : b - l ≤ W * logb 2 (2+b))
    (h : (1-(2+b)⁻¹)^2 * (l*L - K*(C+(1+log (2+l)))) ≤ log 2 * P + K*I) :
    b*(L/log 2) - charge W L K C I * logb 2 (2+b) ≤ P := by
  have hx := one_log (hl.trans hl')
  have hy : 0 ≤ log (2+l) := log_nonneg (by linarith)
  have ht := (shrink (hl.trans hl') hl hl' hL
    (mul_nonneg hK (show 0 ≤ C + (1+log (2+l)) by positivity))).trans h
  have hg : C + (1+log (2+l)) ≤ (C+1+log 2)*logb 2 (2+b) := by
    have hv : log (2+b) = log 2 * logb 2 (2+b) :=
      (mul_div_cancel₀ _ log_two_pos.ne').symm
    linarith only [hv,log_le_log (by positivity : 0 < 2+l) (add_le_add le_rfl hl'),hx,
      mul_le_mul_of_nonneg_left hx hC]
  rw [charge,← mul_div_assoc,div_mul_eq_mul_div,← sub_div,div_le_iff₀ log_two_pos]
  linarith only [ht,mul_le_mul_of_nonneg_left hx (mul_nonneg hK hI),
    mul_le_mul_of_nonneg_left hx hL,mul_le_mul_of_nonneg_right hd hL,
    mul_le_mul_of_nonneg_left hg hK]

theorem level_nn (M : Model) (σ : Equiv.Perm Sensor) : 0 ≤ level M σ := by
  unfold level
  positivity

include hm in
theorem integers :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ c, M.FiniteLengths c → M.MSE b c →
    (M.mStar σ + M.remStar σ ≤ 8 ∨ M.AlmostSure b c) →
    b * level M σ - B * logb 2 (2+(b:ℝ)) ≤ cost 1 (M.lengths c) := by
  obtain ⟨T⟩ := M.basis_exists σ
  obtain ⟨a,K,C,D,ha,hK,hC,hD,h⟩ := mean T hm
  obtain ⟨W,hW,hs⟩ := scales T ha hD
  let I := 2 + ∫ x, ‖x‖ ∂M.μ
  let L := log 2 * level M σ
  have hl := log_two_pos
  have hL : 0 ≤ L := mul_nonneg hl.le (level_nn _ _)
  have hI : 0 ≤ I := add_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨charge W L K C I,by unfold charge;positivity,?_⟩
  filter_upwards [hs] with b hb
  obtain ⟨l,n,hl',hn,hd,hb',hz⟩ := hb
  intro c hf he hc
  have hu := h ((2+(b:ℝ))⁻¹) (by positivity)
    (by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) (by simp))
    b n l hl' hn hb' hz c hf he hc
  rw [mul_assoc (l:ℝ) (log 2)] at hu
  have hm' := absorb (Nat.cast_nonneg l) (Nat.cast_le.mpr (hl'.trans hn)) hL hK hC hI hd hu
  rwa [show L/log 2 = level M σ by unfold L;rw [mul_comm,mul_div_cancel_right₀ _ hl.ne']] at hm'

end ThreeSensors.Model.TestBasis.Experiment

end
