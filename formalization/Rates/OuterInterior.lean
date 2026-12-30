module

public import Rates.Tight

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


variable {a : Triple} {i j l : Sensor}
def strictRows : Set Triple :=
  {a | ∀ σ : Equiv.Perm Sensor,
    M.b100 (σ 0) < a (σ 0) ∧ M.b110 (σ 0) (σ 1) < a (σ 0) + a (σ 1) ∧
    M.b211 (σ 0) (σ 1) (σ 2) < (∑ k, a k) + a (σ 0) ∧ M.b111 M.mOut < ∑ k, a k}

theorem open_strict : IsOpen M.strictRows := by
  unfold strictRows
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun σ => ?_
  simp only [Set.ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))))

theorem strict_le : M.strictRows ⊆ M.outer := by
  intro a ha σ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha σ
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

variable {M}

theorem Valid.strict_of_not_inner (hm : M.Valid) (ha : a ∈ M.sequential M.MSE)
    (hn : a ∉ M.inner) : a ∈ M.strictRows := by
  have ho := hm.sequential_outer ha
  have hl : ¬ M.b111 M.mIn ≤ ∑ k, a k := by
    intro ht
    exact hn fun σ => ⟨(ho σ).1,(ho σ).2.1,(ho σ).2.2.1,ht⟩
  have hh : ∃ q, M.Exception q := by
    by_contra h
    rw [M.eq_of_no_exception h] at hl
    exact hl (ho 1).2.2.2
  obtain ⟨q,hq⟩ := hh
  intro σ
  obtain ⟨h₁,h₂,h₃,_⟩ := ho σ
  have o := Order3.of_perm σ
  exact ⟨h₁.lt_of_ne fun e => hl (hm.total_single hq ha o e.symm),
    h₂.lt_of_ne fun e => hl (hm.total_pair hq ha o e.symm),
    h₃.lt_of_ne fun e => hl (hm.total_double hq ha o e.symm),hm.total_strict hq ha⟩

theorem outer_single (ha : a ∈ M.outer) (i : Sensor) : (M.cutRank {i}:ℝ) ≤ a i := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  obtain ⟨σ,rfl,_,_⟩ := o.perm
  exact (ha σ).1

theorem outer_pair (ha : a ∈ M.outer) (o : Order3 i j l) :
    (M.cutRank {i,j} : ℝ) ≤ ∑ k ∈ ({i,j} : Finset Sensor), a k := by
  rw [Finset.sum_insert (by simp [o.ij]),Finset.sum_singleton]
  obtain ⟨σ,rfl,rfl,rfl⟩ := o.perm
  exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (ha σ).2.1

theorem outer_cuts (M : Model) : M.outer ⊆ M.cuts := by
  intro a ha S
  have enum : ∀ S : Finset Sensor, S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
      S = {0,1} ∨ S = {0,2} ∨ S = {1,2} ∨ S = Finset.univ := by decide
  rcases enum S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · simpa only [Finset.sum_singleton] using outer_single ha 0
  · simpa only [Finset.sum_singleton] using outer_single ha 1
  · simpa only [Finset.sum_singleton] using outer_single ha 2
  · exact outer_pair ha Order3.base
  · exact outer_pair ha Order3.base.flip
  · exact outer_pair ha Order3.base.rot
  have ht := (ha 1).2.2.2
  have hm := M.half_le_mOut
  unfold b111 at ht
  linarith [show (M.cutRank Finset.univ:ℝ) ≤ M.s from Nat.cast_le.mpr (M.cutRank_le _),
    Nat.cast_nonneg (α:=ℝ) M.τ,Nat.cast_nonneg (α:=ℝ) M.fDim,Nat.cast_nonneg (α:=ℝ) M.cDim]

end ThreeSensors.Model

end
