module

public import Rates.Frames

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Frame

open Real FD
variable {Ω : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (D : Frame Ω V)


theorem entropy_upper {d : ℕ} (f : V →ₗ[ℝ] Coords d) :
    Allow D.w (fun t => H (D.obs f t)) (fun t => D.fine t * d) := by
  obtain ⟨K,hK,hf⟩ := upper_linear f
  have hl := log_two_pos
  refine ⟨log 2 * ((d+1 : ℝ) * (K+6)),by positivity,fun t => ?_⟩
  have ht := h_predict (fun i => f (D.x t i)) (fun _ => 0) ⊤
    (Nat.zero_le (D.n t)) (fun _ _ _ => rfl)
  simp only [h_top,Nat.cast_zero,sub_zero,pow_zero,one_mul] at ht
  refine ht.trans (add_le_add_right ?_ _)
  have h₁ := avg_mono (fun i => hf (D.x t i))
  rw [avg_mul] at h₁
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [D.pos t,mul_le_mul_of_nonneg_left (D.first t) hK.le]

theorem view_upper (A : Submodule ℝ V) :
    Allow D.w (fun t => H (D.view A t)) (fun t => D.fine t * (finrank ℝ V - dimR A)) := by
  simpa only [view,dim_off] using D.entropy_upper (off A)

theorem full_lower :
    Allow D.w (fun t => D.fine t * finrank ℝ V) (fun t => H (D.view ⊥ t)) :=
  ⟨1,zero_le_one,fun t => by rw [one_mul]; exact D.prior t⟩

theorem view_lower (A : Submodule ℝ V) :
    Allow D.w (fun t => D.fine t * (finrank ℝ V - dimR A)) (fun t => H (D.view A t)) := by
  obtain ⟨B,hB⟩ := A.exists_isCompl
  have hh := D.joint_view A B
  rw [hB.inf_eq_bot] at hh
  have hd : dimR A + dimR B = finrank ℝ V := by
    unfold dimR
    exact_mod_cast dim_add_of_isCompl hB
  refine ((D.full_lower.add hh).add (D.view_upper B)).imp fun t => ?_
  have hsub := H_subadd (D.view A t) (D.view B t)
  have hc := h_triangle (D.view ⊥ t) (D.view A t ⊓ D.view B t) ⊤
  rw [h_top,h_top,inf_top_eq] at hc
  rw [Pi.zero_apply]
  linarith [congrArg (D.fine t * ·) hd]

theorem mono_info (P : D.Label) {A B : Submodule ℝ V} (hab : A ≤ B) :
    Allow D.w (D.info P A) (D.info P B) := by
  refine (D.mono_view hab).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold info
  linarith [h_triangle (P t) (D.view B t) (D.view A t),
    h_mono (P t) (show D.view B t ⊓ D.view A t ≤ D.view B t from inf_le_left)]

theorem entropy_mono (P : D.Label) :
    Allow D.w (fun t => H (P t)) (D.info P ⊤) := by
  refine (D.view_upper ⊤).imp fun t => ?_
  rw [dimR,dim_top,sub_self,mul_zero]
  unfold info
  have hh := h_triangle (P t) (D.view ⊤ t) ⊤
  rw [h_top,h_top,inf_top_eq] at hh
  linarith

theorem incr (P Q : D.Label) (hle : ∀ t, P t ≤ Q t) {A B : Submodule ℝ V} (hab : A ≤ B) :
    Allow D.w (fun t => D.info Q B t - D.info Q A t)
      (fun t => D.info P B t - D.info P A t) := by
  refine (D.mono_view hab).imp fun t => ?_
  have ha := h_add_eq (L := D.view A t) (P := P t) (R := Q t) (inf_le_left.trans (hle t))
  have hb := h_add_eq (L := D.view B t) (P := P t) (R := Q t) (inf_le_left.trans (hle t))
  have h₁ := h_triangle (P t) (D.view B t) (Q t ⊓ D.view A t)
  have h₂ := h_mono (D.view B t) (show Q t ⊓ D.view A t ≤ D.view A t from inf_le_right)
  have h₃ := h_mono (P t) (show D.view B t ⊓ (Q t ⊓ D.view A t) ≤ Q t ⊓ D.view B t from
    le_inf (inf_le_right.trans inf_le_left) inf_le_left)
  rw [Pi.zero_apply]
  unfold info
  linarith

section
variable {I : Type} [Fintype I] [Nonempty I]

theorem mix (P X Y Z T : Setoid I) :
    h P Z + h P T - (h P X + h P Y) ≤ h Z X + h Z Y + h T (X ⊓ Y) +
      H X + H Y - H Z - H T := by
  have hc := h_subadd X Y (P ⊓ Z)
  have hx := h_mono Z (show P ⊓ X ≤ X from inf_le_right)
  have hy := h_mono Z (show P ⊓ Y ≤ Y from inf_le_right)
  have ht := h_mono T (show X ⊓ Y ⊓ (P ⊓ Z) ≤ X ⊓ Y from inf_le_left)
  have hi := H_anti (show T ⊓ (X ⊓ Y ⊓ (P ⊓ Z)) ≤ P ⊓ T from
    le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left)) inf_le_left)
  unfold h at *
  rw [show X ⊓ (P ⊓ Z) = Z ⊓ (P ⊓ X) by ac_rfl,
      show Y ⊓ (P ⊓ Z) = Z ⊓ (P ⊓ Y) by ac_rfl] at hc
  linarith
end

theorem submod (P : D.Label) (A B : Submodule ℝ V) :
    Allow D.w (fun t => D.info P (A ⊔ B) t + D.info P (A ⊓ B) t)
      (fun t => D.info P A t + D.info P B t) := by
  have h₁ := D.mono_view (show A ≤ A ⊔ B from le_sup_left)
  have h₂ := D.mono_view (show B ≤ A ⊔ B from le_sup_right)
  have h₃ := (D.view_upper A).add (D.view_upper B)
  have h₄ := (D.view_lower (A ⊔ B)).add (D.view_lower (A ⊓ B))
  refine ((((h₁.add h₂).add (D.joint_view A B)).add h₃).add h₄).imp fun t => ?_
  simp only [Pi.zero_apply,info]
  linarith [mix (P t) (D.view A t) (D.view B t) (D.view (A ⊔ B) t) (D.view (A ⊓ B) t),
    congrArg (D.fine t * ·) (dimR_law A B)]

theorem local_mono (P : D.Label) {K : Submodule ℝ V}
    (hp : Allow D.w (D.info P K) 0) {A B : Submodule ℝ V} (hab : A ≤ B ⊔ K) :
    Allow D.w (D.info P A) (D.info P B) := by
  refine (((D.mono_info P hab).add (D.submod P B K)).add hp).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold info
  linarith [h_nonneg (P t) (D.view (B ⊓ K) t)]


end ThreeSensors.Frame

end
