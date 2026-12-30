module

public import Rates.Flags
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


abbrev Coord (d : ℕ) := Fin d → ℝ

@[simp] theorem dim_coord (k : ℕ) : finrank ℝ (Coord k) = k := by simp [Coord]

theorem dim_chart (k d : ℕ) : finrank ℝ (ChartCoords k d) = k*d := by
  simp [ChartCoords, Nat.mul_comm]

section
variable {k d : ℕ}

theorem chart_apply (x : ChartCoords k d) (v : Coord k) (j : Fin d) :
    chartMap x v j = ∑ i, x (j,i) * v i := by
  simp [chartMap, LinearMap.sum_apply]

def matrixToMap (k d : ℕ) : ChartCoords k d →ₗ[ℝ] (Coord k →ₗ[ℝ] Coord d) where
  toFun := chartMap
  map_add' := by
    intro x y
    ext v j
    simp [chart_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    ext v j
    simp [chart_apply,Finset.mul_sum,mul_assoc]

theorem chart_unit (x : ChartCoords k d) (i : Fin k) (j : Fin d) :
    chartMap x (Pi.single i 1) j = x (j,i) := by
  simp [chart_apply, Pi.single_apply]

theorem matrix_surj : Function.Surjective (matrixToMap k d) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp ?_
  · rw [dim_chart,Module.finrank_linearMap,dim_coord,dim_coord]
  · intro x y he
    funext p
    rw [← chart_unit x p.2 p.1,← chart_unit y p.2 p.1]
    exact congrArg (fun f : Coord k →ₗ[ℝ] Coord d => f (Pi.single p.2 1) p.1) he

/-- The block that must vanish in a chart respecting G. -/
def block (A : Submodule ℝ (Coord k)) (B : Submodule ℝ (Coord d)) :
    ChartCoords k d →ₗ[ℝ] (A →ₗ[ℝ] (Coord d ⧸ B)) where
  toFun x := B.mkQ.comp ((matrixToMap k d x).comp A.subtype)
  map_add' := by intro x y; ext z; simp
  map_smul' := by intro r x; ext z; simp

theorem block_surj (A : Submodule ℝ (Coord k)) (B : Submodule ℝ (Coord d)) :
    Function.Surjective (block A B) := by
  intro f
  obtain ⟨g,hg⟩ := f.exists_extend
  obtain ⟨s,hs⟩ := B.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr B.mkQ_surjective)
  obtain ⟨x,hx⟩ := matrix_surj (s.comp g)
  refine ⟨x,?_⟩
  change B.mkQ.comp ((matrixToMap k d x).comp A.subtype) = f
  rw [hx,LinearMap.comp_assoc,hg,← LinearMap.comp_assoc,hs,LinearMap.id_comp]

theorem dim_block (A : Submodule ℝ (Coord k)) (B : Submodule ℝ (Coord d)) :
    finrank ℝ (block A B).ker + finrank ℝ A * (d - finrank ℝ B) = k * d := by
  have hh := B.finrank_quotient_add_finrank
  rw [dim_coord] at hh
  have h := (block A B).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (block_surj A B),dim_top,Module.finrank_linearMap,dim_chart] at h
  rw [show d - finrank ℝ B = finrank ℝ (Coord d ⧸ B) by omega,add_comm]
  exact h

theorem block_ker (A : Submodule ℝ (Coord k)) (B : Submodule ℝ (Coord d))
    (x : ChartCoords k d) :
    x ∈ (block A B).ker ↔ ∀ v ∈ A, chartMap x v ∈ B := by
  rw [LinearMap.mem_ker]
  constructor
  · intro he v hv
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun he ⟨v,hv⟩)
  · intro h
    exact LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).mpr (h v v.2)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def graphIn (e : (Coord k × Coord d) ≃ₗ[ℝ] V) (x : ChartCoords k d) :
    Coord k →ₗ[ℝ] V := e.toLinearMap.comp (LinearMap.id.prod (chartMap x))

omit [FiniteDimensional ℝ V] in
@[simp] theorem graphIn_apply (e : (Coord k × Coord d) ≃ₗ[ℝ] V)
    (x : ChartCoords k d) (v : Coord k) : graphIn e x v = e (v,chartMap x v) := rfl

omit [FiniteDimensional ℝ V] in
theorem graphIn_inj (e : (Coord k × Coord d) ≃ₗ[ℝ] V) (x : ChartCoords k d) :
    Function.Injective (graphIn e x) :=
  fun _ _ h => congrArg Prod.fst (e.injective h)

omit [FiniteDimensional ℝ V] in
theorem graphIn_range (e : (Coord k × Coord d) ≃ₗ[ℝ] V) (x : ChartCoords k d) :
    (graphIn e x).range = (chartMap x).graph.map e.toLinearMap := by
  rw [graphIn,LinearMap.range_comp,LinearMap.graph_eq_range_prod]

omit [FiniteDimensional ℝ V] in
theorem graphIn_dim (e : (Coord k × Coord d) ≃ₗ[ℝ] V) (x : ChartCoords k d) :
    finrank ℝ ((chartMap x).graph.map e.toLinearMap) = k := by
  rw [← graphIn_range, LinearMap.finrank_range_of_inj (graphIn_inj e x),dim_coord]

omit [FiniteDimensional ℝ V] in
theorem graph_inter (e : (Coord k × Coord d) ≃ₗ[ℝ] V) (G : Submodule ℝ V)
    (x : ChartCoords k d) :
    finrank ℝ ↥((chartMap x).graph.map e.toLinearMap ⊓ G) =
      finrank ℝ (G.comap (graphIn e x)) := by
  rw [← graphIn_range, ← Submodule.map_comap_eq]
  exact dim_map_eq _ _ (fun v _ h => (graphIn_inj e x) (by rwa [map_zero]))

end

end ThreeSensors

end
