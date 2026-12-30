module

public import Rates.Coupled

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun


variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)

open FD
variable (S : M.FiniteRun Ω) (e : ∀ t, R.D.I t ≃ S.D.I t)
  (hn : R.D.n = S.D.n)

include e hn in
theorem same_info (P : R.D.Label) (Q : S.D.Label) (A : Submodule ℝ M.X)
    (hp : ∀ t x y, P t x y ↔ Q t (e t x) (e t y))
    (hx : ∀ t x, R.D.x t x - S.D.x t (e t x) ∈ A) :
    R.D.info P A = S.D.info Q A := by
  have he (t) (x) : off A (R.D.x t x) = off A (S.D.x t (e t x)) := by
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker_off]
    exact hx _ _
  funext t
  refine h_equiv (e t) (hp t) ?_
  intro x y
  unfold ThreeSensors.Frame.view ThreeSensors.Frame.obs grid
  simp only [Setoid.ker_def,hn,he]

theorem same_info_sup (i : Sensor) (A : M.Family) :
    Alike R.D.w (R.single i A)
      (R.D.info (R.msg i) (M.foot A ⊔ (M.reading i).ker)) :=
  ⟨R.D.mono_info _ le_sup_left,R.D.local_mono _ (R.fixed i) le_rfl⟩

include e hn in
theorem same_local (hw : R.D.w = S.D.w) (hb : R.D.scale = S.D.scale) (i : Sensor)
    (hp : ∀ t x y, R.msg i t x y ↔ S.msg i t (e t x) (e t y))
    (hx : ∀ t x, M.reading i (R.D.x t x) = M.reading i (S.D.x t (e t x))) :
    R.SameLocal S i := by
  intro A _
  have he := R.same_info S e hn _ _ (M.foot A ⊔ (M.reading i).ker) hp (by
    intro t x
    apply Submodule.mem_sup_right
    rw [LinearMap.mem_ker,map_sub,hx,sub_self])
  have hh := S.same_info_sup i A
  rw [← hw,← he] at hh
  refine (hh.trans (R.same_info_sup i A).symm).imp fun t => ?_
  rw [psi,psi,hb]
  ring

include e hn in
theorem same_slack
    (hp : ∀ i t x y, R.msg i t x y ↔ S.msg i t (e t x) (e t y))
    (hx : ∀ t x, R.D.x t x = S.D.x t (e t x)) (q : ℚ) (i : Sensor) :
    R.slack q i = S.slack q i := by
  have he (A) (t) (x) : R.D.x t x - S.D.x t (e t x) ∈ (A : Submodule ℝ M.X) := by
    rw [hx,sub_self]
    exact zero_mem _
  have ha t x y : R.all t x y ↔ S.all t (e t x) (e t y) := by
    rw [R.all_eq Order3.base,S.all_eq Order3.base]
    exact and_congr (and_congr (hp _ _ _ _) (hp _ _ _ _)) (hp _ _ _ _)
  have hb (A) : R.joint A = S.joint A := R.same_info S e hn _ _ _ ha (he _)
  have hc (A) : R.single i A = S.single i A := R.same_info S e hn _ _ _ (hp i) (he _)
  funext t
  simp only [slack,hb,hc]

end ThreeSensors.Model.FiniteRun

end
