module

public import Rates.Fibers

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

section
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem dim_map_ker (P : Submodule ℝ V) (f : V →ₗ[ℝ] W) :
    finrank ℝ (P.map f) + finrank ℝ ↥(P ⊓ f.ker) = finrank ℝ P := by
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq P, Submodule.map_comap_subtype] at h
  exact h

omit [FiniteDimensional ℝ W] in
theorem dim_map_eq (P : Submodule ℝ V) (f : V →ₗ[ℝ] W)
    (h : ∀ x ∈ P, f x = 0 → x = 0) : finrank ℝ (P.map f) = finrank ℝ P := by
  have hd : Disjoint P f.ker := Submodule.disjoint_def.mpr fun x hx hfx => h x hx hfx
  have e := dim_map_ker P f
  rw [hd.eq_bot, finrank_bot, add_zero] at e
  exact e

theorem dim_quot_map (P Q : Submodule ℝ V) :
    finrank ℝ (P.map Q.mkQ) + finrank ℝ ↥(P ⊓ Q) = finrank ℝ P := by
  have e := dim_map_ker P Q.mkQ
  rw [Submodule.ker_mkQ] at e
  exact e

theorem dim_quot_map_sup (P Q : Submodule ℝ V) :
    finrank ℝ (P.map Q.mkQ) + finrank ℝ Q = finrank ℝ ↥(P ⊔ Q) := by
  have := dim_quot_map P Q
  have := Submodule.finrank_sup_add_finrank_inf_eq P Q
  omega

theorem dim_top (V : Type) [AddCommGroup V] [Module ℝ V] :
    finrank ℝ ↥(⊤ : Submodule ℝ V) = finrank ℝ V :=
  finrank_top _ _

omit [FiniteDimensional ℝ W] in
theorem dim_restr_le (P Q : Submodule ℝ V) (f : V →ₗ[ℝ] W) (hf : Q ≤ f.ker) :
    finrank ℝ (P.map f) ≤ finrank ℝ (P.map Q.mkQ) := by
  have := dim_quot_map P Q
  have := dim_map_ker P f
  have := Submodule.finrank_mono (inf_le_inf (le_refl P) hf)
  omega

theorem dim_congr {P : Submodule ℝ V} {Q : Submodule ℝ W} (f : V →ₗ[ℝ] W)
    (h : ∀ x ∈ P, f x ∈ Q) (hi : ∀ x ∈ P, f x = 0 → x = 0) :
    finrank ℝ P ≤ finrank ℝ Q := by
  rw [← dim_map_eq P f hi]
  exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr fun x hx => h x hx)

theorem dim_add_of_disjoint {P Q : Submodule ℝ V} (h : Disjoint P Q) :
    finrank ℝ ↥(P ⊔ Q) = finrank ℝ P + finrank ℝ Q := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [h.eq_bot, finrank_bot, add_zero] at e
  exact e

theorem dim_add_of_isCompl {P Q : Submodule ℝ V} (h : IsCompl P Q) :
    finrank ℝ P + finrank ℝ Q = finrank ℝ V := by
  rw [← dim_add_of_disjoint h.disjoint, h.sup_eq_top, dim_top]

end

end ThreeSensors

end
