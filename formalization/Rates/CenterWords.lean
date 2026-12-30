module

public import Rates.Experiment
public import Rates.PlayCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Experiment


open Cross FD Real
variable {M : Model} {σ : Equiv.Perm Sensor} {T : M.TestBasis σ} (D : T.Scale) (X : T.Experiment)


def given : Setoid X.Ω :=
  Setoid.ker Prod.fst ⊓ Setoid.ker (fun u => D.marks u.2)

theorem condition :
    Allow fee (fun X : T.Experiment => h X.msg (X.given D))
      (fun X => h X.msg ((frame T).view M.F.ker X)) := by
  have he := LinearMap.ker_comp_of_ker_eq_bot M.F (LinearMap.ker_eq_bot.mpr D.inj)
  obtain ⟨K,hK,hb⟩ := norm_of_ker_le
    (show (D.Q.comp M.F).ker ≤ (off M.F.ker).ker by rw [he,ker_off])
  have ht : Allow fee (fun X => h ((frame T).view M.F.ker X) (X.given D)) 0 := by
    apply (frame T).near (off M.F.ker) _ K
    intro X u v huv
    have hc : u.1 = v.1 := huv.1
    have hr : Quantize.round (D.out u.2) = Quantize.round (D.out v.2) :=
      congrArg Prod.snd (show D.marks u.2 = D.marks v.2 from huv.2)
    have hd := Quantize.round_close (x:=D.out u.2) (y:=D.out v.2) hr
    rw [D.out_eq,D.out_eq,← map_sub,← map_sub] at hd
    let z := T.stim u.2 - T.stim v.2
    have he' : (X.run u).1 - (X.run v).1 = ((2:ℝ)^X.n)⁻¹ • z := by
      simp only [run,Scale.trial,shifts,hc,add_sub_add_left_eq_sub,smul_sub,z]
    change (2:ℝ)^X.n * ‖off M.F.ker ((X.run u).1 - (X.run v).1)‖ ≤ K
    rw [he',map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_inv_cancel_left₀ (by positivity)]
    exact (hb z).trans (mul_le_of_le_one_right hK.le hd)
  refine ht.imp fun X => ?_
  rw [Pi.zero_apply,sub_zero,sub_le_iff_le_add]
  exact h_pass X.msg ((frame T).view M.F.ker X) (X.given D)

theorem average :
    h X.msg (X.given D) =
      avg (fun i => h (Setoid.ker (D.play X.c X.s (X.x i) X.n X.l).words)
        (Setoid.ker (D.marks (l:=X.l)))) := by
  apply h_fibers (Equiv.refl X.Ω)
  · intro i p t
    let P := D.play X.c X.s (X.x i) X.n X.l
    change M.messages X.c (Scale.trial T X.s (X.x i) X.n p) =
      M.messages X.c (Scale.trial T X.s (X.x i) X.n t) ↔ P.words p = P.words t
    constructor
    · intro e
      unfold P
      rw [D.play_words,D.play_words,e]
    intro e
    rw [← D.play_unpack,← D.play_unpack,e]
  intro u v
  exact Iff.rfl

def good (X : T.Experiment) := M.mStar σ + M.remStar σ ≤ 8 ∨
  ∀ u, M.error X.c (X.run u) ≤ ((2:ℝ)^X.b)⁻¹

theorem offset_bound :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ X : T.Experiment,
    ((X.l:ℝ)+3)*a*2^X.n ≤ (2:ℝ)^X.b → X.good →
    X.l * log 2 * ((M.mStar σ:ℝ)+M.relDim σ) ≤
      h X.msg (X.given D) + K*(1 + log (2+(X.l:ℝ)) + X.fee) := by
  obtain ⟨a,K,ha,hk,h⟩ := D.play_residual
  obtain ⟨A,hA,he⟩ := D.play_prior
  refine ⟨a,A+K,ha,by positivity,fun X hX hg => ?_⟩
  have hh (i : X.I) :=
    (he X.l X.c X.s (X.x i) X.n).trans (add_le_add le_rfl
      (h X.b X.n X.l hX X.c X.s (X.x i) (hg.imp_right (fun e p => e (i,p)))))
  have hu := avg_mono hh
  rw [avg_const,avg_add,avg_add,avg_const,avg_mul,avg_add,avg_const,← X.average D] at hu
  have hv : 0 ≤ log (2+(X.l:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) X.l])
  have hw := X.fee_le (f:=fun u => M.penalty X.c X.b (X.run u)) fun _ => le_rfl
  rw [avg_prod] at hw
  unfold run at hw
  have hz : 0 ≤ X.fee := zero_le_one.trans X.one_le
  refine hu.trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  linarith only [mul_nonneg hA hv,mul_nonneg hA hz,mul_le_mul_of_nonneg_left hw hk]

end ThreeSensors.Model.TestBasis.Experiment

end
