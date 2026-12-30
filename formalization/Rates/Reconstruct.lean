module

public import Rates.Prior

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Frame

open Real FD
variable {Ω : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (D : Frame Ω V)


variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The prediction actually available from P, with its measured first moment
error at target scale. -/
def Recover (P : D.Label) (F : V →ₗ[ℝ] W) : Prop :=
  ∃ y : ∀ t, D.I t → W, (∀ t i j, P t i j → y t i = y t j) ∧
    ∀ t, avg (fun i => (2:ℝ)^D.b t * ‖F (D.x t i) - y t i‖) ≤ D.w t

theorem predict (P : D.Label) (F : V →ₗ[ℝ] W) (hp : D.Recover P F)
    {d : ℕ} (p : W →ₗ[ℝ] Coords d) :
    Allow D.w (fun t => h (D.obs (p.comp F) t) (P t))
      (fun t => (D.fine t - D.scale t) * d) := by
  obtain ⟨y,hy,he⟩ := hp
  obtain ⟨K,hK,hp⟩ := upper_linear p
  have hl := log_two_pos
  refine ⟨log 2 * ((d+1 : ℝ) * (K+6)),by positivity,fun t => ?_⟩
  have ht := h_predict (fun i => p (F (D.x t i))) (fun i => p (y t i)) (P t) (D.hb t)
    (fun i j h => congrArg p (hy t i j h))
  rw [sub_mul] at ht
  refine ht.trans (add_le_add_right ?_ _)
  have h₁ := avg_mono (fun i => mul_le_mul_of_nonneg_left (hp (F (D.x t i) - y t i))
    (by positivity : 0 ≤ (2:ℝ)^D.b t))
  simp only [map_sub,mul_left_comm ((2:ℝ)^D.b t) K,avg_mul K] at h₁
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [D.pos t,mul_le_mul_of_nonneg_left (he t) hK.le]

theorem posterior (P : D.Label) (F : V →ₗ[ℝ] W) (hp : D.Recover P F)
    (A : Submodule ℝ V) :
    Allow D.w (fun t => h (D.view (A ⊓ F.ker) t) (P t ⊓ D.view A t))
      (fun t => (D.fine t - D.scale t) * dimR (A.map F)) := by
  let T := A.map F
  obtain ⟨p,hp'⟩ := (coordEquiv T).symm.toLinearMap.exists_extend
  have hk : (off A).ker ⊓ (p.comp F).ker ≤ (off (A ⊓ F.ker)).ker := by
    rw [ker_off,ker_off]
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,?_⟩
    let u : T := ⟨F x,⟨x,hx,rfl⟩⟩
    have hu : (coordEquiv T).symm u = 0 := (DFunLike.congr_fun hp' u).symm.trans hx'
    exact congrArg Subtype.val ((coordEquiv T).symm.map_eq_zero_iff.mp hu)
  refine ((D.predict P F hp p).add (D.joint_obs hk)).imp fun t => ?_
  let Q := D.obs (p.comp F) t
  let L := D.view A t
  let R := D.view (A ⊓ F.ker) t
  have hh := h_triangle R Q (P t ⊓ L)
  have h₁ := h_mono Q (show P t ⊓ L ≤ P t from inf_le_left)
  have h₂ := h_mono R (show Q ⊓ (P t ⊓ L) ≤ L ⊓ Q from
    le_inf (inf_le_right.trans inf_le_right) inf_le_left)
  rw [Pi.zero_apply]
  change h R (P t ⊓ L) - (D.fine t - D.scale t) * ↑(finrank ℝ T) ≤
    h Q (P t) + h R (L ⊓ Q) - _
  linarith

theorem gain (P : D.Label) {A B : Submodule ℝ V} (hAB : B ≤ A) :
    Allow D.w (fun t => D.fine t * (dimR A - dimR B) + D.info P B t)
      (fun t => D.info P A t + h (D.view B t) (P t ⊓ D.view A t)) := by
  refine (((D.view_lower B).add (D.view_upper A)).add (D.mono_view hAB)).imp fun t => ?_
  let X := D.view A t
  let Y := D.view B t
  have h₁ := h_compare (P t) Y X
  have h₂ := h_drop (P t) X Y
  rw [inf_comm X Y] at h₂
  have h₃ : H Y - H X ≤ h Y X := by
    unfold h
    exact sub_le_sub_right (H_anti inf_le_left) _
  rw [Pi.zero_apply]
  unfold info
  dsimp [X,Y] at h₁ h₂ h₃
  linarith

theorem target (P : D.Label) (F : V →ₗ[ℝ] W) (hp : D.Recover P F)
    (A : Submodule ℝ V) :
    Allow D.w (fun t => D.scale t * (dimR A - dimR (A ⊓ F.ker)) + D.info P (A ⊓ F.ker) t)
      (D.info P A) := by
  refine ((D.posterior P F hp A).add (D.gain P (show A ⊓ F.ker ≤ A from inf_le_left))).imp
    fun t => ?_
  have h : dimR (A.map F) + dimR (A ⊓ F.ker) = dimR A := by
    unfold dimR
    exact_mod_cast dim_map_ker A F
  rw [show dimR (A.map F) = dimR A - dimR (A ⊓ F.ker) from eq_sub_of_add_eq h]
  linarith

end ThreeSensors.Frame

end
