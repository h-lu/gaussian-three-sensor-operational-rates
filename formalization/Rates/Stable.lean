module

public import Rates.LocalFee

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Empirical

open MeasureTheory Filter Real FD ProbabilityTheory
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {S : Set V} {r d : ℝ}

structure Stable (μ : Measure V) (S : Set V) (r d : ℝ) : Prop where
  meas : MeasurableSet S
  lower : 1/2 ≤ r
  mass : r < μ.real S
  move : ∀ z : V, ‖z‖ ≤ d → ∀ g : V → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
    Integrable g μ → Integrable (S.indicator fun x => g (x+z)) μ ∧
    r * (∫ x, S.indicator (fun y => g (y+z)) x ∂μ) ≤ ∫ x, g x ∂μ

theorem stable_gaussian [IsGaussian μ] (hs : μ.support = Set.univ)
    (hi : Integrable (fun x => ‖x‖) μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ S : Set V, Stable μ S (1-δ) (D*δ^2) := by
  obtain ⟨D,hD,h⟩ := Gaussian.gentle hs hi
  refine ⟨D,hD,fun δ hδ hδ' => ?_⟩
  obtain ⟨S,hS,hm,hg⟩ := h δ hδ hδ'
  exact ⟨S,hS,by linarith,hm,hg⟩

structure Balance (μ : Measure V) (r b : ℝ) (f : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  finite : Integrable f μ
  bound : r * (∫ x, f x ∂μ) ≤ b

section
omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
variable {b c : ℝ} {f g : V → ℝ}

theorem Balance.add (h : Balance μ r b f) (k : Balance μ r c g) :
    Balance μ r (b+c) (fun x => f x + g x) :=
  ⟨fun _ => add_nonneg (h.nonneg _) (k.nonneg _),h.finite.add k.finite,by
    rw [integral_add h.finite k.finite,mul_add];exact add_le_add h.bound k.bound⟩

theorem Balance.mul (h : Balance μ r b f) {K : ℝ} (hk : 0 ≤ K) :
    Balance μ r (K*b) (fun x => K*f x) :=
  ⟨fun _ => mul_nonneg hk (h.nonneg _),h.finite.const_mul _,by
    rw [integral_const_mul,mul_left_comm];exact mul_le_mul_of_nonneg_left h.bound hk⟩

theorem Balance.upper (h : Balance μ r b f) (hl : b ≤ c) : Balance μ r c f :=
  ⟨h.nonneg,h.finite,h.bound.trans hl⟩
end

variable {J : Type} [Fintype J] [Nonempty J]

def mix (S : Set V) (z : J → V) (g : V → ℝ) (x : V) :=
  avg fun j => S.indicator (fun y => g (y+z j)) x

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem Stable.average (h : Stable μ S r d)
    {z : J → V} (hz : ∀ j, ‖z j‖ ≤ d) {g : V → ℝ}
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (hi : Integrable g μ) :
    Balance μ r (∫ x, g x ∂μ) (mix S z g) := by
  have he := fun j => h.move _ (hz j) _ hg hn hi
  obtain ⟨ha,hb⟩ := avg_integral (fun j => (he j).1)
  refine ⟨fun x => avg_nonneg (fun j => Set.indicator_nonneg (fun _ _ => hn _) _),ha,?_⟩
  unfold mix
  rw [hb,← avg_mul]
  exact avg_le fun j => (he j).2

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nonempty J] [MeasurableSpace V] [BorelSpace V] in
theorem mix_avg {I : Type} [Fintype I] {x : I → V} (hx : ∀ i, x i ∈ S)
    (z : J → V) (g : V → ℝ) :
    avg (fun i => mix S z g (x i)) = avg (fun u : I × J => g (x u.1 + z u.2)) := by
  rw [avg_prod]
  exact avg_congr fun i => avg_congr fun j => Set.indicator_of_mem (hx i) _

end ThreeSensors.Empirical

end
