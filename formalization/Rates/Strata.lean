module

public import Rates.Adapted
public import Rates.RowBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Observations

variable (O : Observations)

theorem dual_dim : finrank ℝ (Dual ℝ O.X) = O.n := by
  rw [n]
  exact Subspace.dual_finrank_eq

/-- Stratum in which the dimension of intersection with G is exactly a. -/
def incidence (G : Submodule ℝ (Dual ℝ O.X)) (k a : ℕ) :
    Set (Submodule ℝ (Dual ℝ O.X)) := {P | finrank ℝ P = k ∧ finrank ℝ ↥(P ⊓ G) = a}

theorem smooth_incidence (G : Submodule ℝ (Dual ℝ O.X)) (k a : ℕ)
    (ha : a ≤ k) (hk : k ≤ O.n) :
    O.SmoothStratum k (a * (O.n - k - (finrank ℝ G - a))) (O.incidence G k a) := by
  refine ⟨Nat.mul_le_mul ha (Nat.sub_le _ _), ?_⟩
  rintro P ⟨hP,hi⟩
  obtain ⟨e,A,B,he⟩ := adapted_exists (k:=k) (d:=O.n - k) P G hP
    (by rw [O.dual_dim]; omega)
  refine ⟨hP,e,0,he.zero,OpenPartialHomeomorph.refl _, (block A B).ker,Set.mem_univ _,
    contDiffOn_id,contDiffOn_id,?_,?_⟩
  · have hd := he.firstDim.trans hi
    have hs := he.secondDim
    have eq : finrank ℝ G - a = finrank ℝ B := by omega
    rw [eq,← hd]
    exact dim_block A B
  · intro x _
    change (finrank ℝ ((chartMap x).graph.map e.toLinearMap) = k ∧
      finrank ℝ ↥((chartMap x).graph.map e.toLinearMap ⊓ G) = a) ↔ x ∈ (block A B).ker
    rw [graphIn_dim, eq_self_iff_true, true_and, ← hi]
    exact he.fiber x

theorem incidence_codim {n k g a h : ℕ} (hk : k ≤ n) (ha : a ≤ g)
    (hl : h ≤ a) (hr : h + k + g ≤ n + a) :
    h * (h + Nat.dist (n-k) g) ≤ a * (n - k - (g - a)) := by
  unfold Nat.dist
  by_cases hkg : g ≤ n-k
  · exact Nat.mul_le_mul hl (by omega)
  · rw [mul_comm a]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem smooth_cover {k : ℕ} (hk : k ≤ O.n) (h₀ : ℕ) (hpos : 1 ≤ h₀) :
    ∃ family : Set (Set (Submodule ℝ (Dual ℝ O.X))), family.Countable ∧
      (∀ S ∈ family, ∃ c : ℕ, h₀ * (h₀ + Nat.dist (O.n - k) O.g) ≤ c ∧
        O.SmoothStratum k c S) ∧
      ∀ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F →
        (h₀ : ℝ) ≤ (O.model F).gap → O.row F ∈ ⋃₀ family := by
  let I : Set (ℚ × ℕ) := {p | (p.1:ℝ) ≠ 0 ∧ (p.1:ℝ) ≠ 1 ∧ p.2 ≤ k ∧
    p.2 ≤ O.g ∧ h₀ ≤ p.2 ∧ h₀ + k + O.g ≤ O.n + p.2}
  let s : (ℚ × ℕ) → Set (Submodule ℝ (Dual ℝ O.X)) :=
    fun p => O.incidence (O.Gq p.1) k p.2
  refine ⟨s '' I, (Set.to_countable _).image _, ?_, ?_⟩
  · rintro _ ⟨⟨q,a⟩,⟨hz,hu,ha,hg,hl,hr⟩,rfl⟩
    have hs := O.smooth_incidence (O.Gq q) k a ha hk
    rw [O.Gq_dim (q:=q) hz hu] at hs
    exact ⟨_,incidence_codim hk hg hl hr,hs⟩
  · intro F hf hgap
    obtain ⟨q,he,hl,hr⟩ := O.intersects_excess F hf hpos hgap
    let a := finrank ℝ ↥(O.row F ⊓ O.Gq q)
    have ha : a ≤ k := (Submodule.finrank_mono inf_le_left).trans_eq (O.row_dim F hf)
    have hg : a ≤ O.g :=
      (Submodule.finrank_mono inf_le_right).trans_eq (O.Gq_dim he.nonzero he.nonunit)
    exact Set.mem_sUnion.mpr ⟨s (q,a),⟨(q,a),⟨he.nonzero,he.nonunit,ha,hg,hl,hr⟩,rfl⟩,
      O.row_dim F hf,rfl⟩

end ThreeSensors.Observations

end
