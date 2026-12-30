module

public import Rates.HighReports

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


namespace Books
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {m n l : ℕ} (B : Books m G H)
  {e : ℝ} (X : Probe.Family B.A n e) (Z : Probe.Family B.W l e)

def design (i : X.I × X.I × Z.I) := B.reports (X.P i.1) (X.P i.2.1) (Z.P i.2.2)

theorem design_bound (u : Point G) :
    avg (fun i => flag ((B.design X Z i).fail u)) ≤ 8*B.risk + 7*e := by
  let test := fun a b w => flag (B.invalid a b w)
  let A (i : X.I) := (X.P i).pick u.1.1
  let C (j : X.I) := (X.P j).pick (-u.1.2)
  let W (t : Z.I) := (Z.P t).pick u.2
  let pay a b := avg (fun z => test a b (W z))
  let q (a b : Bits m) := avg (fun w => flag (B.bad ((a,b),w)))
  have hz (a b : Bits m) : pay (some a) (some b) ≤ 2*q a b + e := by
    have ht := Z.bound u.2 (test (some a) (some b)) (fun _ => flag_nn _)
    rw [show test (some a) (some b) none = 1 by simp [test,flag,invalid],mul_one] at ht
    exact ht
  have hy (a : Bits m) : avg (fun j => pay (some a) (C j)) ≤
      4 * avg (q a) + 3 * e := by
    have ht := X.bound (-u.1.2) (pay (some a)) (fun _ => avg_nonneg fun _ => flag_nn _)
    rw [show pay (some a) none = 1 by simp [pay,test,flag,invalid],mul_one] at ht
    refine ht.trans ?_
    have hh := avg_mono (hz a)
    rw [avg_add,avg_mul,avg_const] at hh
    linarith only [hh]
  have ht := X.bound u.1.1 (fun a => avg (fun j => pay a (C j)))
    (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => flag_nn _)
  rw [show avg (fun j => pay none (C j)) = 1 by simp [pay,test,flag,invalid],mul_one] at ht
  rw [avg_prod]
  simp only [avg_prod (I:=X.I) (J:=Z.I)]
  refine ht.trans ?_
  have hh := avg_mono hy
  rw [avg_add,avg_mul,avg_const] at hh
  have he : B.risk = avg fun a => avg (q a) := by
    rw [risk,avg_prod,avg_prod (I:=Bits m) (J:=Bits m)]
  rw [he]
  linarith only [hh]

open MeasureTheory
include X Z in
theorem fixed {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → Point G) (hx : ∀ f : Point G → ℝ, Measurable (fun ω => f (x ω))) :
    ∃ R : Reports G H n l, (∫ ω, flag (R.fail (x ω)) ∂μ) ≤ 8*B.risk + 7*e := by
  let f (i : X.I × X.I × Z.I) (ω : Ω) := flag ((B.design X Z i).fail (x ω))
  have hi (i) : Integrable (f i) μ := (integrable_const (1:ℝ)).mono'
    (hx (fun v => flag ((B.design X Z i).fail v))).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (flag_nn _)];exact flag_le _)
  obtain ⟨h₁,h₂⟩ := avg_integral hi
  obtain ⟨i,hi'⟩ := select (fun j => ∫ ω, f j ω ∂μ)
  refine ⟨B.design X Z i,hi'.trans ?_⟩
  rw [← h₂]
  exact (integral_mono h₁ (integrable_const _) (fun ω => B.design_bound X Z (x ω))).trans_eq
    (by simp)
end Books

end ThreeSensors.Projection

end
