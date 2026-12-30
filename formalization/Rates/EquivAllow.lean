module

public import Rates.Frames

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


structure Alike {Ω : Type*} (w f g : Ω → ℝ) : Prop where
  le : Allow w f g
  ge : Allow w g f

variable {Ω : Type*} {w f g r s : Ω → ℝ}
namespace Alike

theorem symm (h : Alike w f g) : Alike w g f := ⟨h.ge,h.le⟩
theorem of_eq (h : ∀ t, f t = g t) : Alike w f g :=
  ⟨Allow.exact fun t => (h t).le, Allow.exact fun t => (h t).ge⟩

theorem trans (h : Alike w f g) (k : Alike w g r) : Alike w f r :=
  ⟨h.le.trans k.le,k.ge.trans h.ge⟩

theorem add (h : Alike w f g) (k : Alike w r s) :
    Alike w (fun t => f t + r t) (fun t => g t + s t) := ⟨h.le.add k.le,h.ge.add k.ge⟩

theorem sub (h : Alike w f g) (k : Alike w r s) :
    Alike w (fun t => f t - r t) (fun t => g t - s t) :=
  ⟨(h.le.add k.ge).imp fun t => by linarith,(h.ge.add k.le).imp fun t => by linarith⟩

theorem imp (h : Alike w f g) (he : ∀ i, r i - s i = f i - g i) : Alike w r s :=
  ⟨h.le.imp fun t => (he t).le,h.ge.imp fun t => by linarith [he t]⟩

theorem mono (h : Alike w f g) (hw : ∀ i, w i ≤ r i) : Alike r f g :=
  ⟨h.le.mono hw,h.ge.mono hw⟩

end Alike

namespace FD
variable {I : Type} [Fintype I] [Nonempty I]

theorem h_pass (P Q L : Setoid I) : h P L ≤ h Q L + h P Q :=
  (h_triangle _ _ _).trans (add_le_add le_rfl (h_mono _ inf_le_left))

theorem h_mix (P Q X L : Setoid I) : h P Q - h P L ≤
    h X Q - h X L + h Q L + h P X := by
  have h₁ := h_compare P L Q
  have h₂ := h_compare X L Q
  have h₃ := h_mono P (show L ⊓ Q ≤ L from inf_le_left)
  have h₆ := h_triangle L P (X ⊓ Q)
  have h₇ := h_mono L (show P ⊓ (X ⊓ Q) ≤ P ⊓ Q from inf_le_inf_left _ inf_le_right)
  have h₈ := h_mono P (show X ⊓ Q ≤ X from inf_le_left)
  have h₉ := h_drop X Q L
  rw [inf_comm Q L] at h₉
  linarith

end FD

end ThreeSensors

end
