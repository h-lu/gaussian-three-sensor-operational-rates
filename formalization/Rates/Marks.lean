module

public import Rates.Posterior

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Frame


open Real FD Quantize
variable {Ω : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : Frame Ω V} {L Q R : D.Label} {A B : Submodule ℝ V} {a b : ℝ}

structure Marks (D : Frame Ω V) (L Q : D.Label) (A : Submodule ℝ V) (a : ℝ) : Prop where
  near : Allow D.w (cond (D.view A) (fun t => Q t ⊓ L t)) 0
  upper : Allow D.w (cond Q L) (fun t => D.fine t * a)

theorem Marks.meet (hq : D.Marks L Q A a) (hr : D.Marks L R B b) :
    D.Marks L (fun t => Q t ⊓ R t) (A ⊓ B) (a+b) := by
  constructor
  · refine (((hq.near.add hr.near).add (D.joint_view A B))).imp fun t => ?_
    simp only [cond,Pi.zero_apply]
    let U := Q t ⊓ R t ⊓ L t
    have hl : U ≤ Q t ⊓ L t := inf_le_inf inf_le_left le_rfl
    have hm : U ≤ R t ⊓ L t := inf_le_inf inf_le_right le_rfl
    linarith only [h_pass (D.view (A ⊓ B) t) (D.view A t ⊓ D.view B t) U,
      h_subadd (D.view A t) (D.view B t) U,h_mono (D.view A t) hl,h_mono (D.view B t) hm]
  refine (hq.upper.add hr.upper).imp fun t => ?_
  unfold cond
  linarith only [h_subadd (Q t) (R t) (L t)]

variable (D)
theorem marks_lattice (hL : D.Within A L) {d : ℕ} (f : V →ₗ[ℝ] Coords d)
    {Z : ∀ t, D.I t → Coords d} {r : ℝ} (hr : 0 < r)
    (hz : ∀ t i, ∃ w, r • Z t i = real w) {K : ℝ}
    (h : ∀ t i j, L t i j →
      ‖(2:ℝ)^D.n t • f (D.x t i - D.x t j) - (Z t i - Z t j)‖ ≤ K) :
    D.Marks L (fun t => Setoid.ker (Z t)) (A ⊓ f.ker) d := by
  let Q := fun t => Setoid.ker (Z t)
  constructor
  · have he : Allow D.w (cond (D.obs f) (fun t => Q t ⊓ L t)) 0 := by
      apply D.near _ _ K
      intro t i j hij
      have hi := h t i j hij.2
      rwa [show Z t i = Z t j from hij.1,sub_self,sub_zero,norm_smul,
        Real.norm_of_nonneg (by positivity)] at hi
    have hj : (off A).ker ⊓ f.ker ≤ (off (A ⊓ f.ker)).ker := by simp
    refine ((he.add hL.near).add (D.joint_obs hj)).imp fun t => ?_
    simp only [Pi.zero_apply,cond]
    let U := Q t ⊓ L t
    unfold view
    linarith only [h_pass (D.obs (off (A ⊓ f.ker)) t) (D.obs (off A) t ⊓ D.obs f t) U,
      h_subadd (D.obs (off A) t) (D.obs f t) U,h_mono (D.obs (off A) t) (show U ≤ L t from inf_le_right)]
  have H : Allow D.w (cond Q (fun t => D.obs f t ⊓ L t)) 0 := by
    apply Allow.const D.pos (log 2 * (((d:ℝ)+1)*(r*(K+1)+6)))
    intro t
    rw [Pi.zero_apply,zero_add]
    let g := fun i => r • Z t i
    have hn : grid 0 g ≤ Q t := by
      intro i j hij
      change Quantize.round ((2:ℝ)^0 • g i) = Quantize.round ((2:ℝ)^0 • g j) at hij
      obtain ⟨u,hu⟩ := hz t i
      obtain ⟨v,hv⟩ := hz t j
      have huv : u = v := by
        unfold g at hij
        rw [pow_zero,one_smul,one_smul,hu,hv] at hij
        funext k
        simpa [Quantize.round,real] using congrFun hij k
      have e := hu.trans ((congrArg real huv).trans hv.symm)
      change Z t i = Z t j
      simpa only [inv_smul_smul₀ hr.ne'] using congrArg (fun y => r⁻¹ • y) e
    refine (h_anti _ hn).trans (h_near g _ 0 ?_)
    intro i j hij
    have h₁ := grid_close (n:=D.n t) (X:=fun u => f (D.x t u)) hij.1
    rw [← map_sub,← Real.norm_of_nonneg (show 0 ≤ (2:ℝ)^D.n t by positivity),← norm_smul] at h₁
    have h₂ := h t i j hij.2
    rw [norm_sub_rev] at h₂
    unfold g
    rw [pow_zero,one_mul,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans (add_le_add h₂ h₁)) hr.le
  refine (H.add (D.entropy_upper f)).imp fun t => ?_
  simp only [Pi.zero_apply,cond]
  linarith only [h_triangle (Q t) (D.obs f t) (L t),h_le_H (D.obs f t) (L t)]

end ThreeSensors.Frame

end
