module

public import Rates.HighImages

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


variable {G A : Type} [AddCommGroup G] [Fintype A]

/-- A finite list of translates. Index zero is also available for a miss.
Only the relation on successful reports enters the reconstruction argument. -/
structure Probe (f : A → G) (n : ℕ) where
  index : G → Fin (n+1)
  pick : G → Option A
  offset : ∀ x y a b, index x = index y → pick x = some a → pick y = some b →
    x - f a = y - f b

namespace Probe
variable {n : ℕ} {f : A → G}
def empty (f : A → G) : Probe f 0 where
  index _ := 0
  pick _ := none
  offset _ _ _ _ _ h := by contradiction

variable [Nonempty A]
omit [AddCommGroup G] in
theorem recover {x : G} (h : x ∈ imageOf f) : f (Function.invFun f x) = x := by
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
  exact Function.invFun_eq ⟨a,ha⟩

def push (u : G) (P : Probe f n) : Probe f (n+1) where
  index x := if x-u ∈ imageOf f then 0 else (P.index x).succ
  pick x := if x-u ∈ imageOf f then some (Function.invFun f (x-u)) else P.pick x
  offset x y a b he hx hy := by
    by_cases h₁ : x-u ∈ imageOf f <;> by_cases h₂ : y-u ∈ imageOf f <;>
      simp only [h₁,h₂,ite_true,ite_false,Fin.succ_inj,Fin.succ_ne_zero,
        Option.some.injEq] at he hx hy
    · rw [← hx,← hy,recover h₁,recover h₂,sub_sub_cancel,sub_sub_cancel]
    · exact False.elim ((Fin.succ_ne_zero _) he.symm)
    exact P.offset _ _ _ _ he hx hy

variable [Fintype G]
def density (f : A → G) := ((imageOf f).card:ℝ)/Fintype.card G
omit [Nonempty A] in
theorem density_nn (f : A → G) : 0 ≤ density f := by unfold density;positivity
omit [Nonempty A] in
theorem density_le (f : A → G) : density f ≤ 1 :=
  (div_le_one (by positivity : 0 < (Fintype.card G:ℝ))).mpr
    (Nat.cast_le.mpr (Finset.card_le_univ _))

theorem choose_one (hf : Fintype.card A ≤ 2*(imageOf f).card)
    (v : Option A → ℝ) (hv : ∀ a, 0 ≤ v a) (x : G) (r : ℝ) :
    avg (fun u => if x-u ∈ imageOf f then v (some (Function.invFun f (x-u))) else r) ≤
      density f * (2*avg (fun a => v (some a))) + (1-density f)*r := by
  let Z := imageOf f
  let w (z : G) := if z ∈ Z then v (some (Function.invFun f z)) else r
  have he : (∑ z, w z) = ∑ z ∈ Z, v (some (Function.invFun f z)) +
      ((Fintype.card G:ℝ)-Z.card)*r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ Z) w,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
    congr 1
    · exact Finset.sum_congr rfl (fun _ h => ite_eq_left h)
    rw [Finset.filter_notMem_eq_sdiff]
    have hw : ∀ z ∈ Finset.univ \ Z, w z = r := fun _ h => ite_eq_right (Finset.mem_sdiff.mp h).2
    rw [Finset.sum_congr rfl hw,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset
      (Finset.subset_univ _),Finset.card_univ,Nat.cast_sub (Finset.card_le_univ _)]
  have hi : Set.InjOn (Function.invFun f) (↑Z) := by
    intro a ha b hb e
    exact (recover ha).symm.trans ((congrArg f e).trans (recover hb))
  have hq : (∑ z ∈ Z, v (some (Function.invFun f z))) ≤ ∑ a, v (some a) :=
    Finset.sum_le_sum_of_injOn _ hi (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => hv _)
  refine le_trans (le_of_eq (avg_equiv (Equiv.subLeft x) _ w (fun _ => rfl))) ?_
  rw [avg,he]
  have hG : 0 < (Fintype.card G:ℝ) := by positivity
  have ha := avg_nonneg (fun a => hv (some a))
  have hc : (Fintype.card A:ℝ) ≤ 2*Z.card := by exact_mod_cast hf
  have hsum : ∑ a, v (some a) = Fintype.card A * avg (fun a => v (some a)) :=
    (mul_div_cancel₀ _ (by positivity : (Fintype.card A:ℝ) ≠ 0)).symm
  rw [div_le_iff₀ hG]
  change _ ≤ (Z.card/(Fintype.card G:ℝ) * _ + (1 - Z.card/(Fintype.card G:ℝ))*r) * _
  rw [add_mul,sub_mul,sub_mul,sub_mul,mul_right_comm ((Z.card:ℝ)/_),div_mul_cancel₀ _ hG.ne',
    mul_right_comm ((Z.card:ℝ)/_),div_mul_cancel₀ _ hG.ne']
  linarith only [hsum,hq,mul_le_mul_of_nonneg_right hc ha]
end Probe

end ThreeSensors.Projection

end
