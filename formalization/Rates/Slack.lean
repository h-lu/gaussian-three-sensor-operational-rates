module

public import Rates.Narrow

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


theorem rank_narrow (q : ℚ) :
    dimR M.N - dimR (M.narrow q) ≤ M.rd M.H + M.eDir (.affine q) - M.qSmall := by
  have h := dimR_map (M.modulus.mkQ.comp (M.pencilBlock q)) M.N
  rw [Submodule.map_comp,LinearMap.ker_comp,Submodule.ker_mkQ,M.pencil_image] at h
  have hq : dimR ((M.E (.affine q)).map M.modulus.mkQ) + dimR M.modulus =
      dimR (M.E (.affine q) ⊔ M.modulus) := by
    unfold dimR
    exact_mod_cast dim_quot_map_sup _ _
  have he : M.E (.affine q) ⊔ M.modulus ≤ M.T ⊔ (M.H ⊔ M.E (.affine q)) := by
    rw [modulus,M.small_edges]
    exact sup_le (le_sup_of_le_right le_sup_right)
      (sup_le le_sup_left (le_sup_of_le_right (inf_le_left.trans le_sup_left)))
  have hl := dimR_mono he
  rw [← M.rd_sup] at hl
  have hd : dimR M.modulus = M.qSmall + dimR M.T := (M.rd_sup _).symm
  rw [narrow,eDir]
  linarith

variable {M} {q : ℚ}
theorem Exception.inner_t (h : M.Exception q) : M.tOf M.mIn = M.eDir (.affine q) := by
  rw [h.inner_eq]
  exact M.tOf_mu (.affine q)

theorem Exception.axis_ne (h : M.Exception q) (i : Sensor) : Dir.affine q ≠ .axis i := by
  fin_cases i <;> simp [h.nonzero,h.nonunit]

theorem Exception.branch (h : M.Exception q) (i : Sensor) :
    M.w i + M.qi i ≤ M.g i + M.kap i ∧
    M.w i + M.qi i ≤ M.v i + M.rd M.H + M.tOf M.mIn := by
  have hu := M.axis_other i (h.axis_ne i)
  have he := (M.axis_bounds i).1
  have hl := M.inner_tests.line _ (M.inner_tests.coord i)
  rw [h.inner_t] at hl ⊢
  constructor
  · linarith
  · have hd : M.g i + M.qi i ≤ M.v i + M.rd M.H := M.rd_submod _ _
    linarith

namespace FiniteRun

variable {Ω : Type*} (R : M.FiniteRun Ω)

def saving (t : Ω) := R.D.scale t * M.b111 M.mIn - ∑ i, R.lengths t i
def waste (t : Ω) := R.D.scale t * (M.qSmall + M.rd M.C₀) - R.phi (M.net M.small) t
def step (q : ℚ) (t : Ω) := R.phi (M.narrow q) t - R.phi (M.net M.small) t
def slack (q : ℚ) (i : Sensor) (t : Ω) :=
  R.joint (M.narrow q) t - R.joint (M.net M.small) t -
    (R.single i (M.narrow q) t - R.single i (M.net M.small) t)
def extra (i : Sensor) (t : Ω) := R.D.scale t * M.drop i -
  R.phi (M.Ki i) t + R.phi (M.side M.small i) t

theorem waste_nonneg : Allow R.D.w 0 R.waste := by
  have h := R.net_bound Order3.base M.small_le
  rw [M.small_shared] at h
  exact h.imp fun t => by rw [Pi.zero_apply,waste,qSmall];linarith

theorem slack_nonneg (q : ℚ) (i : Sensor) : Allow R.D.w 0 (R.slack q i) :=
  (R.inc (M.net_narrow q) i).imp fun t => by rw [Pi.zero_apply,slack];linarith

theorem slack_eq (h : M.Exception q) (i : Sensor) (t : Ω) :
    R.psi i (M.narrow q) t - R.psi i (M.net M.small) t = R.step q t + R.slack q i t := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  have h₁ := M.dim_projS (M.narrow q) i
  have h₂ := M.dim_projS (M.net M.small) i
  rw [narrow_side h] at h₁
  rw [M.net_inf _ o] at h₂
  unfold step slack phi psi
  linarith [congrArg (R.D.scale t * ·) h₁,congrArg (R.D.scale t * ·) h₂]

theorem slack_upper (q : ℚ) (i : Sensor) :
    Allow R.D.w (R.slack q i) (fun t => R.loss i M.N t + R.extra i t) := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  have h₁ := R.loss_nonneg (M.small_net_le.trans M.N_le) i
  refine (h₁.add (R.inc (M.narrow_le q) i)).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold slack extra phi loss drop Ki
  rw [M.net_inf _ o]
  linarith

theorem saving_le (h : M.Exception q) (hm : M.Valid) :
    Allow R.D.w R.saving (fun t => R.step q t - R.waste t) := by
  refine ((R.budget Order3.base hm).add (R.incr_le (M.narrow_le q))).imp fun t => ?_
  rw [saving,R.total_eq,M.b111_eq hm,h.inner_t,step,waste]
  linarith [mul_le_mul_of_nonneg_left (M.rank_narrow q) (R.D.scale_nonneg t)]

end FiniteRun

end ThreeSensors.Model

end
