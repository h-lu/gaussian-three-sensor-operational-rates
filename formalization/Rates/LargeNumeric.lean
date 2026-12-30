module

public import Rates.Tags

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {R S ρ : ℝ} {m k : ℕ}

theorem Range.estimate (r : Range R S ρ) (hdim : m+k ≤ 8)
    {D C U H T₁ T₂ A B W : ℝ}
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂) (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : 0 ≤ W)
    (hA : A ≤ R^m*T₁) (hB : B ≤ R^m*T₂) (hu : U * (R^6 * ρ^8) ≤ A*B)
    (hh : H * S^2 ≤ W^2 * (4*A*T₂))
    (hc : D^2 ≤ U * R^k * C * H) :
    D * ρ ≤ (C+1) * W * R^m * T₁ * T₂ := by
  have hr := r.rpos
  have hs := r.spos
  have hp := r.ppos
  have he : R^8 * ρ^2 ≤ R^6 * ρ^8 * S^2 := by
    have hx : R^2 = S^2*ρ^2 := by rw [r.expand,mul_pow]
    calc
      _ = R^6 * ρ^4 * S^2 := by
        rw [show R^8 = R^6*R^2 from by ring,hx]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ r.factor (by decide)) (by positivity)) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hr 8)
  have hval : R^m * R^k ≤ R^8 := by
    rw [← pow_add]; exact pow_le_pow_right₀ r.big.le hdim
  calc
    _ = D^2 * (R^8 * ρ^2) := by ring
    _ ≤ U * R^k * C * H * (R^6 * ρ^8 * S^2) :=
      mul_le_mul hc he (by positivity) (by positivity)
    _ = U * (R^6*ρ^8) * (H * S^2) * (R^k * C) := by ring
    _ ≤ (A*B) * (W^2 * (4*A*T₂)) * (R^k * C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hu hh (by positivity) (by positivity)) (by positivity)
    _ ≤ (R^m*T₁*(R^m*T₂)) * (W^2 * (4*(R^m*T₁)*T₂)) * (R^k * C) := by gcongr
    _ = (R^m * R^k) * (4*C) * (W * R^m * T₁ * T₂)^2 := by ring
    _ ≤ R^8 * (C+1)^2 * (W * R^m * T₁ * T₂)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hval (by nlinarith [sq_nonneg (C-1)])
        (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

theorem sum_rate {I J : Type} {S : Finset I} {T : Finset J} (f : I → J)
    {K : ℝ} (h : ∀ t ∈ T, K ≤ qty (part S f t)) : qty T * K ≤ qty S := by
  let A := S.filter (fun x => f x ∈ T)
  have he (t) (ht : t ∈ T) : part A f t = part S f t := by
    ext i
    simp only [mem_part,A,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ ht⟩,h.2⟩⟩
  have hh := qty_parts (f:=f) (T:=T) (S:=A) fun i hi => (Finset.mem_filter.mp hi).2
  refine le_trans ?_ (qty_le (show A ⊆ S from Finset.filter_subset _ _))
  rw [← hh]
  exact le_trans (show qty T * K = ∑ _ ∈ T, K by rw [Finset.sum_const,nsmul_eq_mul];rfl).le
    (Finset.sum_le_sum fun t ht => by rw [he t ht];exact h _ ht)

end ThreeSensors.Cross

end
