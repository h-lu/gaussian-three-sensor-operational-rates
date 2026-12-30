module

public import Rates.Order

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

/-- A simultaneous allowance with a single finite multiplier, uniform over
all indices, including variable alphabets and all quantization scales. -/
def Allow {Ω : Type*} (w f g : Ω → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i ≤ g i + C * w i

namespace Allow
variable {Ω : Type*} {w f g a b : Ω → ℝ}

theorem exact (h : ∀ i, f i ≤ g i) : Allow w f g :=
  ⟨0,le_rfl,fun i => by simpa using h i⟩

theorem refl (f : Ω → ℝ) : Allow w f f := exact fun _ => le_rfl

theorem const (hw : ∀ i, 1 ≤ w i) (c : ℝ)
    (h : ∀ i, f i ≤ g i + c) : Allow w f g :=
  ⟨|c|,abs_nonneg _,fun i => (h i).trans (add_le_add_right
    ((le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg _) (hw i))) _)⟩

theorem imp (h : Allow w f g) (he : ∀ i, a i - b i ≤ f i - g i) : Allow w a b := by
  obtain ⟨C,hc,hh⟩ := h
  exact ⟨C,hc,fun i => by linarith [hh i,he i]⟩

theorem add (h : Allow w f g) (h' : Allow w a b) :
    Allow w (fun i => f i + a i) (fun i => g i + b i) := by
  obtain ⟨C,hc,hh⟩ := h
  obtain ⟨D,hd,hh'⟩ := h'
  exact ⟨C+D,add_nonneg hc hd,fun i => by linarith [hh i,hh' i]⟩

theorem mul (h : Allow w f g) (d : ℝ) (hd : 0 ≤ d := by norm_num) :
    Allow w (fun i => d * f i) (fun i => d * g i) := by
  obtain ⟨C,hc,hh⟩ := h
  exact ⟨d*C,mul_nonneg hd hc,fun i => by linarith [mul_le_mul_of_nonneg_left (hh i) hd]⟩

theorem trans (h : Allow w f g) (h' : Allow w g a) : Allow w f a :=
  (h.add h').imp (fun i => by linarith)

theorem precomp {Δ : Type*} (h : Allow w f g) (p : Δ → Ω) :
    Allow (fun i => w (p i)) (fun i => f (p i)) (fun i => g (p i)) := by
  obtain ⟨C,hc,hh⟩ := h
  exact ⟨C,hc,fun i => hh _⟩

theorem mono {w' : Ω → ℝ} (h : Allow w f g) (hw : ∀ i, w i ≤ w' i) :
    Allow w' f g := by
  obtain ⟨C,hc,hh⟩ := h
  exact ⟨C,hc,fun i => (hh i).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hw i) hc) _)⟩

end Allow

end ThreeSensors

end
