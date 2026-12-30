module

public import Rates.CenterLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Experiment


open Cross FD Real Empirical MeasureTheory ProbabilityTheory Filter
variable {M : Model} {σ : Equiv.Perm Sensor} (T : M.TestBasis σ) (hm : M.Valid)


open scoped Topology

theorem one_log {b : ℝ} (hb : 0 ≤ b) : 1 ≤ logb 2 (2+b) := by
  simpa using logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ)<2)
    (le_add_of_nonneg_right hb)

theorem log_limit : Tendsto (fun b : ℝ => logb 2 (2+b)/b) atTop (𝓝 0) := by
  have ha := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_left atTop 2 (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
  have hb := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)).add
    (tendsto_const_nhds (x:=(1:ℝ)))
  have hc := (ha.mul hb).div_const (log 2)
  rw [zero_mul,zero_div] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb'
  simp only [Function.comp_apply,id_eq,logb]
  field_simp

def margin (g b : ℕ) := g + ⌈logb 2 (2+(b:ℝ))⌉₊

theorem margin_pow (g b : ℕ) :
    (2:ℝ)^g * (2+(b:ℝ)) ≤ 2^margin g b := by
  rw [margin,pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast,← logb_le_iff_le_rpow (by norm_num) (by positivity)]
  exact Nat.le_ceil _

theorem margin_le (g b : ℕ) :
    (margin g b:ℝ) ≤ ((g:ℝ)+2) * logb 2 (2+(b:ℝ)) := by
  have hl := one_log (Nat.cast_nonneg (α:=ℝ) b)
  rw [margin,Nat.cast_add]
  linarith only [hl,Nat.ceil_lt_add_one (zero_le_one.trans hl),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) g)]

theorem margin_eventually (g : ℕ) :
    ∀ᶠ b : ℕ in atTop, 3 * margin g b ≤ b := by
  have ht := (log_limit.const_mul (3*((g:ℝ)+2))).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with b h h'
  change 3*((g:ℝ)+2)*(logb 2 (2+(b:ℝ))/b) < 1 at h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  have hh : 3*(margin g b:ℝ) ≤ b := by linarith [margin_le g b]
  exact_mod_cast hh

theorem margin_constants {a d H : ℝ} (hd : 0 < d) :
    ∃ g : ℕ, 2*a ≤ (2:ℝ)^g ∧ H ≤ d*((2:ℝ)^g)^2 := by
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt (max (2*a) (H/d)) (by norm_num : (1:ℝ)<2)
  obtain ⟨ha',hh'⟩ := max_lt_iff.mp hg
  have ht := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=g)
  refine ⟨g,ha'.le,?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp (hh'.le.trans (le_self_pow₀ ht (by decide)))

theorem scales {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ b : ℕ in atTop, ∃ l n : ℕ, l ≤ n ∧ n ≤ b ∧
      (b:ℝ)-l ≤ W * logb 2 (2+(b:ℝ)) ∧
      ((l:ℝ)+3)*a*2^n ≤ (2:ℝ)^b ∧
      ∀ p : Index M σ l, ‖T.shifts n p‖ ≤ d*((2+(b:ℝ))⁻¹)^2 := by
  obtain ⟨H,_,hh⟩ := T.stim_bound
  obtain ⟨g,ha',hh'⟩ := margin_constants (a:=a) (H:=H) hd
  refine ⟨3*((g:ℝ)+2),by positivity,?_⟩
  filter_upwards [margin_eventually g] with b hb
  let t := margin g b
  let l := b - 3*t
  let n := l + 2*t
  have he : n+t = b := by unfold n l t;omega
  have hl : l ≤ n := Nat.le_add_right _ _
  have hn : n ≤ b := he ▸ Nat.le_add_right _ _
  have hs : (l:ℝ) ≤ (b:ℝ) := Nat.cast_le.mpr (hl.trans hn)
  refine ⟨l,n,hl,hn,?_,?_,?_⟩
  · have he' : (b:ℝ) = (l:ℝ) + 3*t := by exact_mod_cast (show b = l + 3*t by omega)
    linarith only [he',margin_le g b]
  · have hh₁ : (l:ℝ)+3 ≤ 2*(2+(b:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) b]
    have hh₂ := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (2+(b:ℝ)))
    have hh₃ : ((l:ℝ)+3)*a ≤ (2:ℝ)^t := by
      refine le_trans ?_ (margin_pow g b)
      linarith only [hh₂,mul_le_mul_of_nonneg_right hh₁ ha.le]
    rw [← he,pow_add (2:ℝ) n t,mul_comm ((2:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right hh₃ (by positivity)
  intro p
  rw [shifts,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  have ht : H*(2+(b:ℝ))^2 ≤ d*((2:ℝ)^t)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right hh' (sq_nonneg _)) ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (margin_pow _ _) 2) hd.le
  refine (hh l p).trans ?_
  rw [show n = l+2*t from rfl,pow_add,mul_comm 2 t,pow_mul,inv_pow,← div_eq_mul_inv,← mul_div_assoc]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^l)]


end ThreeSensors.Model.TestBasis.Experiment

end
