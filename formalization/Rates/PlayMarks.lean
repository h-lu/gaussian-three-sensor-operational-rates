module

public import Rates.Play

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Scale


open Cross FD Real
variable {M : Model} {σ : Equiv.Perm Sensor} {T : M.TestBasis σ} (D : T.Scale)


theorem grid_box {I : Type} [Fintype I] [Nonempty I] {d l g : ℕ}
    (f : I → Coords d) (h : ∀ i, ‖f i‖ ≤ (2:ℝ)^g * 2^l) :
    FD.H (grid 0 f) ≤ log 2 * (((l:ℝ)+(g:ℝ)+4)*d) := by
  have hb (i j : I) (_ : (⊤ : Setoid I) i j) :
      (2:ℝ)^0 * ‖f j - f i‖ ≤ (2:ℝ)^(l+g+1) := by
    rw [pow_zero,one_mul,pow_succ,pow_add]
    linarith only [h i,h j,norm_sub_le (f j) (f i)]
  have ht := h_diameter f ⊤ 0 (l+g+1) hb
  rw [h_top] at ht
  push_cast at ht
  linarith only [ht]

def marks {l : ℕ} (p : Index M σ l) := (diff p,Quantize.round (D.out p))

theorem diff_bound (M : Model) (σ : Equiv.Perm Sensor) (l : ℕ) :
    FD.H (Setoid.ker (diff (M:=M) (σ:=σ) (l:=l))) ≤ log 2 * (((l:ℝ)+((1:ℕ):ℝ)+4)*M.mStar σ) := by
  let f := diff (M:=M) (σ:=σ) (l:=l)
  have hi (p : Index M σ l) : Cross.integral (f p) :=
    (int_num _).sub (int_num _)
  have he : grid 0 f ≤ Setoid.ker f := by
    intro p t h
    change Quantize.round ((2:ℝ)^0 • f p) = Quantize.round ((2:ℝ)^0 • f t) at h
    rw [pow_zero,one_smul,one_smul] at h
    exact (hi p).eq.symm.trans ((congrArg Quantize.real h).trans (hi t).eq)
  refine (H_anti he).trans (grid_box (l:=l) (g:=1) f ?_)
  intro p
  unfold f diff val
  rw [pow_one,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (num_le _) (num_le _))

set_option maxHeartbeats 500000 in
theorem marks_upper : ∃ K : ℝ, 0 ≤ K ∧ ∀ l,
    FD.H (Setoid.ker (D.marks (l:=l))) ≤
      (l:ℝ) * log 2 * ((M.mStar σ:ℝ)+M.spanDim σ) + K := by
  let e := coordEquiv (M.privateSpan σ)
  let A := e.symm.toLinearMap.comp (T.U.codRestrict _ T.U_mem)
  let B := D.Q.comp ((M.privateSpan σ).subtype.comp e.toLinearMap)
  have he u : B (A u) = D.Q (T.U u) := by simp [A,B]
  obtain ⟨a,ha,ha'⟩ := upper_linear A
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ)<2)
  obtain ⟨b,hb,hb'⟩ := upper_linear B
  refine ⟨log 2 * (5*M.mStar σ + ((g:ℝ)+4)*M.spanDim σ + ((Height M:ℝ)+1)*(b+6)),
    mul_nonneg log_two_pos.le (by positivity),fun l => ?_⟩
  let f := fun p : Index M σ l => A (locals p)
  let L := Setoid.ker (diff (M:=M) (σ:=σ) (l:=l))
  let R := grid 0 (D.out (l:=l))
  have hf := grid_box (g:=g) (l:=l) f (fun p =>
    (ha' _).trans (mul_le_mul hg.le (locals_le p) (norm_nonneg _) (by positivity)))
  have hR : h R (L ⊓ grid 0 f) ≤ log 2 * (((Height M:ℝ)+1)*(b+6)) := by
    apply h_near
    intro p t h
    have h₁ : diff p = diff t := h.1
    have h₂ := grid_close (n:=0) (X:=f) h.2
    rw [pow_zero,one_mul] at h₂
    rw [pow_zero,one_mul,D.out_eq,D.out_eq,T.stim_eq,T.stim_eq,h₁,map_add,map_add,
      add_sub_add_left_eq_sub,← he,← he,← map_sub]
    exact (hb' _).trans (mul_le_of_le_one_right hb.le h₂)
  have hr : h R L ≤ h (grid 0 f) L + h R (L ⊓ grid 0 f) := by
    rw [inf_comm]
    exact h_triangle _ _ _
  have hM : Setoid.ker (D.marks (l:=l)) = R ⊓ L := by
    unfold marks R grid L
    rw [ker_pair,inf_comm]
    simp only [pow_zero,one_smul]
  rw [hM]
  have hd : FD.H L ≤ _ := diff_bound M σ l
  rw [Nat.cast_one] at hd
  unfold spanDim
  unfold h at hr hR
  have ht := H_subadd (grid 0 f) L
  linarith only [hf,hd,hr,hR,ht]

theorem play_prior :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l c s x n,
    let P := D.play c s x n l
    (l:ℝ) * log 2 * ((M.mStar σ:ℝ)+M.relDim σ) ≤
      h (Setoid.ker P.words) (Setoid.ker (D.marks (l:=l))) + K + h ⊥ P.labels := by
  obtain ⟨K,hK,hu⟩ := D.marks_upper
  refine ⟨K,hK,fun l c s x n => ?_⟩
  let P := D.play c s x n l
  have he : P.labels = Setoid.ker P.words ⊓ Setoid.ker (D.marks (l:=l)) :=
    ker_pair P.words P.marks
  have hh : (M.spanDim σ:ℝ) + M.relDim σ =
      (M.mulDim σ 0:ℝ) + M.mulDim σ 1 + M.mulDim σ 2 := by exact_mod_cast M.rel_rank σ
  change _ ≤ h (Setoid.ker P.words) _ + K + h ⊥ P.labels
  rw [h,h,bot_inf_eq,H_bot,he,card_index]
  linarith only [hu l,congrArg (fun z : ℝ => (l:ℝ) * log 2 * z) hh]

end ThreeSensors.Model.TestBasis.Scale

end
