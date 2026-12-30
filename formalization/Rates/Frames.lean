module

public import Rates.EntropyGrid
public import Rates.Allowance
public import Rates.Dim
public import Solution.Factor

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

open FD Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Coordinates of a linear quotient, chosen once independently of the sample. -/
def off (A : Submodule ℝ V) : V →ₗ[ℝ] Coords (finrank ℝ (V ⧸ A)) :=
  (coordEquiv (V ⧸ A)).symm.toLinearMap.comp A.mkQ

@[simp] theorem ker_off (A : Submodule ℝ V) : (off A).ker = A := by
  rw [off,LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _),Submodule.ker_mkQ]

theorem dim_off (A : Submodule ℝ V) :
    (finrank ℝ (V ⧸ A) : ℝ) = (finrank ℝ V : ℝ) - dimR A := by
  rw [eq_sub_iff_add_eq,dimR]
  exact_mod_cast A.finrank_quotient_add_finrank

omit [FiniteDimensional ℝ V] in
theorem norm_of_ker_le {W U : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : V →ₗ[ℝ] W} {g : V →ₗ[ℝ] U} (hf : f.ker ≤ g.ker) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖g x‖ ≤ K * ‖f x‖ := by
  obtain ⟨l,_,he⟩ := factor_on (f := f) (g := g) (P := ⊤) (U := ⊤)
    (fun _ _ h => hf h) (fun _ _ => trivial)
  obtain ⟨K,hK,h⟩ := upper_linear l
  exact ⟨K,hK,fun x => by rw [← he x trivial]; exact h _⟩

/-- Uniform finite experiments at a fine scale `n`, at least as fine as the
required precision `b`. The admissible allowance covers only a first moment
and the prior entropy deficit. Extra terms may be charged to the same weight. -/
structure Frame (Ω : Type*) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] where
  I : Ω → Type
  [fin : ∀ t, Fintype (I t)]
  [ne : ∀ t, Nonempty (I t)]
  x : ∀ t, I t → V
  n : Ω → ℕ
  b : Ω → ℕ
  hb : ∀ t, b t ≤ n t
  w : Ω → ℝ
  pos : ∀ t, 1 ≤ w t
  first : ∀ t, avg (fun i => ‖x t i‖) ≤ w t
  prior : ∀ t, n t * log 2 * finrank ℝ V ≤
    H (grid (n t) (fun i => off ⊥ (x t i))) + w t

attribute [instance] Frame.fin Frame.ne

namespace Frame
variable {Ω : Type*} (D : Frame Ω V)

abbrev Label := ∀ t, Setoid (D.I t)

def fine (t : Ω) : ℝ := D.n t * log 2
def scale (t : Ω) : ℝ := D.b t * log 2

@[instance_reducible] def obs {d : ℕ} (f : V →ₗ[ℝ] Coords d) : D.Label :=
  fun t => grid (D.n t) (fun i => f (D.x t i))

@[instance_reducible] def view (A : Submodule ℝ V) : D.Label := D.obs (off A)

def info (P : D.Label) (A : Submodule ℝ V) (t : Ω) : ℝ := h (P t) (D.view A t)

theorem scale_nonneg (t : Ω) : 0 ≤ D.scale t :=
  mul_nonneg (Nat.cast_nonneg _) log_two_pos.le

variable {d e k : ℕ}

theorem near (f : V →ₗ[ℝ] Coords d) (P : D.Label) (K : ℝ)
    (hs : ∀ t i j, P t i j → (2:ℝ)^D.n t * ‖f (D.x t i - D.x t j)‖ ≤ K) :
    Allow D.w (fun t => h (D.obs f t) (P t)) 0 := by
  apply Allow.const D.pos (log 2 * ((d+1 : ℝ) * (K+6)))
  intro t
  rw [Pi.zero_apply,zero_add]
  exact h_near _ _ _ (fun i j h => by rw [← map_sub]; exact hs _ _ _ h)

theorem mono_obs {f : V →ₗ[ℝ] Coords d} {g : V →ₗ[ℝ] Coords e} (hs : f.ker ≤ g.ker) :
    Allow D.w (fun t => h (D.obs g t) (D.obs f t)) 0 := by
  obtain ⟨K,hK,h⟩ := norm_of_ker_le hs
  apply D.near _ _ K
  intro t i j hij
  have hd := grid_close (n:=D.n t) (X := fun i => f (D.x t i)) hij
  rw [← map_sub] at hd
  calc
    _ ≤ (2:ℝ)^D.n t * (K * ‖f (D.x t i - D.x t j)‖) :=
      mul_le_mul_of_nonneg_left (h _) (by positivity)
    _ ≤ K := by rw [mul_left_comm]; exact mul_le_of_le_one_right hK.le hd

theorem joint_obs {f : V →ₗ[ℝ] Coords d} {g : V →ₗ[ℝ] Coords e}
    {u : V →ₗ[ℝ] Coords k} (hs : f.ker ⊓ g.ker ≤ u.ker) :
    Allow D.w (fun t => h (D.obs u t) (D.obs f t ⊓ D.obs g t)) 0 := by
  rw [← LinearMap.ker_prod] at hs
  obtain ⟨K,hK,h⟩ := norm_of_ker_le hs
  apply D.near _ _ K
  intro t i j hij
  have hd := grid_close (n:=D.n t) (X := fun i => f (D.x t i)) hij.1
  have hd' := grid_close (n:=D.n t) (X := fun i => g (D.x t i)) hij.2
  rw [← map_sub] at hd hd'
  calc
    _ ≤ (2:ℝ)^D.n t * (K * ‖(f.prod g) (D.x t i - D.x t j)‖) :=
      mul_le_mul_of_nonneg_left (h _) (by positivity)
    _ ≤ K := by
      rw [mul_left_comm]
      apply mul_le_of_le_one_right hK.le
      rw [LinearMap.prod_apply,Prod.norm_def,mul_max_of_nonneg _ _ (by positivity)]
      exact max_le hd hd'

theorem mono_view {A B : Submodule ℝ V} (hAB : A ≤ B) :
    Allow D.w (fun t => h (D.view B t) (D.view A t)) 0 :=
  D.mono_obs (by simpa only [ker_off] using hAB)

theorem joint_view (A B : Submodule ℝ V) :
    Allow D.w (fun t => h (D.view (A ⊓ B) t) (D.view A t ⊓ D.view B t)) 0 :=
  D.joint_obs (by simp)

end ThreeSensors.Frame

end

