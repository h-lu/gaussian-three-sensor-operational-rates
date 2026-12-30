module

public import Rates.HighPrecision

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


open Projection Filter
variable {M : Model} {q : ℚ} {r : ℕ}

namespace CycleFactor
variable [NeZero r] (C : M.CycleFactor q r)

include C in
theorem improve_mse (hm : M.Valid) (h : M.Exception q) (hq : harmonic q) (hr : 6000 ≤ r) :
    M.beatsTotal q M.MSE := by
  obtain ⟨U⟩ := C.channels h hq
  obtain ⟨a,ha,ht,hf⟩ := (C.residual_valid 0 hm).flex_total (C.real_only 0 h)
  obtain ⟨H,K,_,hL⟩ := U.window hf
  obtain ⟨J,hR⟩ := U.projected_reports hm
  refine ⟨a + U.projectRate,mse_spacing hm (add_nonneg ha U.project_nonneg)
    (d:=67090*r) (by positivity) (H:=H+J) (K:=K) ?_,?_⟩
  · filter_upwards [eventually_large hr] with t ht'
    obtain ⟨L,h₁,h₂⟩ := hL (depth t)
    obtain ⟨R,bad,h₃,h₄,h₅,h₆⟩ := hR t ht'
    rw [show 67090*r*t = depth t*r by unfold depth;ring]
    refine ⟨M.joins L R,bad,depth t,(h₁.join h₃).mono ?_,⟨h₄,h₅,?_⟩⟩
    · intro i
      simp only [linearBudget,Pi.add_apply]
      exact le_of_eq (by ring)
    intro x y he
    obtain ⟨hl,hh⟩ := report_join.mp he
    obtain ⟨hs,hp⟩ := h₆ x y hh
    have hw := h₂ x y hl hs
    exact ⟨hw.1,fun hx hy => hw.2 (hp hx hy)⟩
  simp only [Pi.add_apply,Finset.sum_add_distrib,ht]
  exact lt_of_lt_of_le (add_lt_add_right U.project_total _) (C.rest_total 0 h)

end CycleFactor

theorem Valid.high (hm : M.Valid) (h : M.Exception q) (hq : harmonic q)
    (hr : 6000 ≤ M.splitRank q) : M.beatsTotal q M.MSE := by
  obtain ⟨C⟩ := factor_exists hr
  exact C.improve_mse hm h hq le_rfl

end ThreeSensors.Model

end
