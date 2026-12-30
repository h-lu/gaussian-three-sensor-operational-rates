module

public import Rates.HighRivals

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


variable {m : ℕ}
abbrev Sums (m : ℕ) := Slots m → Symbol
abbrev Targets (m : ℕ) := Slots m → SumBit

def sums (x : Sample m) : Sums m :=
  fun i => side (atBit x.1.1 i) (atBit x.1.2 i) (x.2 i)
def targets (x : Sample m) : Targets m :=
  fun i => target (atBit x.1.1 i) (atBit x.1.2 i)

def probS (s : Sums m) := ∏ i, massS (s i)
def probT (s : Sums m) (t : Targets m) := ∏ i, massT (s i) (t i)

theorem probS_nn (s : Sums m) : 0 ≤ probS s :=
  Finset.prod_nonneg fun _ _ => massS_nn _
theorem probT_nn (s : Sums m) (t) : 0 ≤ probT s t :=
  Finset.prod_nonneg fun _ _ => massT_nn _ _

theorem probS_sum (m : ℕ) : ∑ s : Sums m, probS s = 1 := by
  unfold probS
  rw [← Fintype.prod_sum (fun _ : Slots m => massS)]
  simp only [massS_sum,Finset.prod_const_one]
theorem probT_sum (s : Sums m) : ∑ t, probT s t = 1 := by
  unfold probT
  rw [← Fintype.prod_sum (fun i => massT (s i))]
  simp only [massT_sum,Finset.prod_const_one]

theorem total_nn {c : Table} (hc : ∀ a b, 0 < c a b) (x : Pair m) : 0 ≤ total c x :=
  Finset.prod_nonneg fun _ _ => (hc _ _).le

theorem total_S (x : Sample m) : 1 ≤ probS (sums x) * (total scoreS x.1)^2 := by
  unfold probS total
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact Finset.one_le_prod₀ (fun i _ => scoreS_ok _ _ _)

theorem total_T (x : Sample m) : 1 ≤ probT (sums x) (targets x) * (total scoreT x.1)^10 := by
  unfold probT total
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact Finset.one_le_prod₀ (fun i _ => scoreT_ok _ _ _)

theorem bit_inj : Function.Injective bit := by
  rintro (_|_) (_|_) h <;> first | rfl | norm_num [bit] at h

theorem same_bit {x y : Sample m} (hs : sums x = sums y)
    (hb : x.1.2 = y.1.2) (hw : x.2 = y.2) : x.1.1 = y.1.1 := by
  apply inject_bits
  funext i
  apply bit_inj
  have he := congrArg symVal (congrFun hs i)
  simp only [sums,side_value,hb,hw] at he
  omega

theorem same_long {x y : Sample m} (hs : sums x = sums y) (hb : x.1 = y.1) : x.2 = y.2 := by
  funext i
  have he := congrArg symVal (congrFun hs i)
  simp only [sums,side_value,hb] at he
  exact Fin.ext (by omega)

end ThreeSensors.Projection

end
