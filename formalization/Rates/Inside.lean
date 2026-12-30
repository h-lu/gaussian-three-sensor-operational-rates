module

public import Rates.Prices
public import Solution.ClosedProgram
public import Solution.Achievability
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable {M : Model} {a : Triple}

theorem exists_supporting_price (ha : a ∉ M.program) :
    ∃ p : Triple, 0 ≤ p ∧ ∀ b ∈ M.program, cost p a < cost p b := by
  obtain ⟨f,u,hu,h⟩ := geometric_hahn_banach_point_closed M.convex_program M.closed_program ha
  let p : Triple := fun i => f ((Pi.basisFun ℝ Sensor) i)
  have hf (b : Triple) : f b = cost p b := by
    calc
      f b = f (∑ i, ((Pi.basisFun ℝ Sensor).repr b i) • (Pi.basisFun ℝ Sensor) i) :=
        congrArg f ((Pi.basisFun ℝ Sensor).sum_repr b).symm
      _ = cost p b := by
        rw [map_sum]
        simp only [cost,p,map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm]
  refine ⟨p,?_,fun b hb => by rw [← hf,← hf]; exact hu.trans (h _ hb)⟩
  have hn : M.n ∈ M.program := program_of_dim fun _ => le_rfl
  intro i
  change 0 ≤ f ((Pi.basisFun ℝ Sensor) i)
  let v := (Pi.basisFun ℝ Sensor) i
  by_contra! hneg
  have hb : f v < 0 := hneg
  let t := (u - f M.n) / f v
  have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr (h M.n hn)) hb
  have hv : 0 ≤ v := by
    intro j
    simp [v,Pi.basisFun_apply,Pi.single_apply]
    split <;> norm_num
  have hle : M.n ≤ M.n + t • v := le_add_of_nonneg_right (smul_nonneg ht.le hv)
  have he := h _ (program_mono hn hle)
  rw [map_add,map_smul,smul_eq_mul,show t * f v = _ from div_mul_cancel₀ _ hb.ne] at he
  linarith

theorem Fits.grant_program {L : Set Dir} {z : Block → ℝ} {u t : ℝ}
    (hf : M.Fits L z u) (ht : M.LineTests L t) (hL : Dir.rational ⊆ L) :
    M.grantRate z u ∈ M.program := by
  refine mem_program_iff.mpr ⟨hf.rate_nonneg ht,z,u,fits_rat_iff.mp (hf.mono hL),?_⟩
  intro i
  change M.n i - (M.n i - grant z u i) ≤ grant z u i
  rw [sub_sub_cancel]

theorem Valid.inner_eq_program (hm : M.Valid) : M.inner = M.program := by
  refine Set.Subset.antisymm ?_ hm.program_subset_inner
  intro a ha
  by_contra hn
  obtain ⟨p,hp,h⟩ := exists_supporting_price hn
  obtain ⟨σ,ho⟩ := exists_order p
  obtain ⟨z,u,hf,he⟩ := hm.price_witness M.inner_tests ho
  exact (h _ (hf.grant_program M.inner_tests (Set.Subset.refl _))).not_ge
    (he.trans_le (price_le ha hp ho))

theorem Valid.inner_uniform (hm : M.Valid) : M.inner ⊆ M.full M.Uniform :=
  hm.inner_eq_program.le.trans hm.program_uniform

theorem Valid.inner_ae (hm : M.Valid) : M.inner ⊆ M.full M.AlmostSure :=
  hm.inner_uniform.trans M.full_uniform_subset_ae

theorem Valid.inner_mse (hm : M.Valid) : M.inner ⊆ M.full M.MSE :=
  hm.inner_eq_program.le.trans hm.program_mse

theorem Valid.inner_nonnegative (hm : M.Valid) (ha : a ∈ M.inner) : 0 ≤ a :=
  (hm.inner_uniform ha).1

theorem inner_subset_outer (M : Model) : M.inner ⊆ M.outer := by
  intro a ha σ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha σ
  exact ⟨h₁,h₂,h₃,(add_le_add le_rfl M.mOut_le_mIn).trans h₄⟩

end ThreeSensors.Model

end
