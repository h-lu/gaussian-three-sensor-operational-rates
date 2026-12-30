module

public import Rates.Alphabet
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Metric
variable {G E P : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {r : ℕ} {C D : ℝ}

def Room (f : G →ₗ[ℝ] E) (r : ℕ) (C : ℝ) : Prop :=
  ∃ j : Coords r → G, (∀ x, ‖j x‖ ≤ C * ‖x‖) ∧
    ∀ x y, ‖x-y‖ ≤ ‖f (j x) - f (j y)‖

theorem Room.mono {f : G →ₗ[ℝ] E} (h : Room f r C) (hcd : C ≤ D) : Room f r D := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j,fun x => (hj x).trans (mul_le_mul_of_nonneg_right hcd (norm_nonneg _)),he⟩

theorem Room.lift {f : G →ₗ[ℝ] E} {g : P →ₗ[ℝ] E} (h : Room g r C) (hd : 0 ≤ D)
    (hl : ∀ x, ∃ y, ‖y‖ ≤ D * ‖x‖ ∧ f y = g x) : Room f r (D*C) := by
  obtain ⟨j,hj,he⟩ := h
  choose k hk hf using hl
  refine ⟨fun x => k (j x),fun x => ?_,fun x y => ?_⟩
  · rw [mul_assoc]
    exact (hk _).trans (mul_le_mul_of_nonneg_left (hj x) hd)
  · rw [hf,hf];exact he x y

theorem room_of_sphere {f : G →ₗ[ℝ] E} (j : Coords r →ₗ[ℝ] G)
    (hj : ∀ x, ‖j x‖ ≤ C * ‖x‖) (h : ∀ x ∈ sphere (0:Coords r) 1, 1 < ‖f (j x)‖) :
    Room f r C := by
  refine ⟨j,hj,fun x y => ?_⟩
  rw [← map_sub,← map_sub]
  by_cases hz : x - y = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have h1 : ‖x-y‖⁻¹ • (x-y) ∈ sphere (0:Coords r) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have h2 := h _ h1
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,
    one_lt_div hp] at h2
  exact h2.le

variable {A : Type} [TopologicalSpace A] [FiniteDimensional ℝ E]
    {F : A → G →ₗ[ℝ] E}

theorem room_near (hc : Continuous (fun p : A × G => F p.1 p.2)) (a : A)
    (hr : r ≤ finrank ℝ (F a).range) :
    ∃ (U : Set A) (C : ℝ), IsOpen U ∧ a ∈ U ∧ ∀ b ∈ U, Room (F b) r C := by
  obtain ⟨l,hl⟩ := (finrank_le_iff_exists_linearMap (R:=ℝ)
    (M:=Coords r) (M':=(F a).range)).mp (by rw [finrank_coords];exact hr)
  let g := (F a).range.subtype.comp l
  obtain ⟨k,hk⟩ := lift_range (f:=F a) (g:=g) (by
    rw [LinearMap.range_comp]
    exact le_trans (Submodule.map_mono le_top)
      (by rw [Submodule.map_top, Submodule.range_subtype]))
  obtain ⟨D,hD,hd⟩ := lower_linear g ((F a).range.subtype_injective.comp hl)
  let j := (2*D) • k
  obtain ⟨C,_,hj⟩ := upper_linear j
  let W := {p : A × Coords r | 1 < ‖F p.1 (j p.2)‖}
  have hw : IsOpen W := isOpen_lt continuous_const (hc.comp
    (continuous_fst.prodMk (j.continuous_of_finiteDimensional.comp continuous_snd))).norm
  have hs : {a} ×ˢ sphere (0:Coords r) 1 ⊆ W := by
    rintro ⟨a',x⟩ ⟨ha,hx⟩
    have he : a' = a := ha
    rw [mem_sphere,dist_zero_right] at hx
    change 1 < ‖F a' ((2*D) • k x)‖
    rw [he,map_smul,hk,norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith [hd x]
  obtain ⟨U,V,hU,_,ha,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) hw hs
  exact ⟨U,C,hU,ha rfl,fun b hb => room_of_sphere j hj fun x hx => hUV
    (show (b,x) ∈ U ×ˢ V from ⟨hb,hV hx⟩)⟩

theorem room_uniform (hc : Continuous (fun p : A × G => F p.1 p.2)) {T : Set A}
    (ht : IsCompact T) (hr : ∀ a ∈ T, r ≤ finrank ℝ (F a).range) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ T, Room (F a) r C := by
  choose U c ho hu h using fun a : T => room_near hc a.val (hr _ a.property)
  obtain ⟨S,hS⟩ := ht.elim_finite_subcover U ho
    (fun a ha => Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hu ⟨a,ha⟩⟩)
  obtain ⟨C,hC⟩ := (S.finite_toSet.image c).bddAbove
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun a ha => ?_⟩
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hS ha)
  exact (h i _ he).mono ((hC ⟨i,hi,rfl⟩).trans (le_max_left _ _))

end ThreeSensors.Arrays

end
