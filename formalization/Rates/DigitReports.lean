module

public import Rates.DigitCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor.Channels


open Projection MeasureTheory
variable {M : Model} {q : ℚ} {r : ℕ} {C : M.CycleFactor q r} (U : C.Channels)


open Packing

theorem measurable_input : Measurable U.input := by
  have h (i) := (U.coord i).continuous_of_finiteDimensional.measurable
  exact ((h _).prodMk (h _)).prodMk (h _)

/-- One finite design is selected for the complete source law at each precision. -/
theorem projected_reports (hm : M.Valid) :
    ∃ H : ℝ, ∀ (t : ℕ), Large r t → ∃ (L : M.Codes) (bad : M.X → Prop),
      M.Budget L (linearBudget U.projectRate (↑(depth t*r):ℝ) H) ∧
      Measurable (fun ω : M.Trial => flag (bad ω.1)) ∧
      (∫ ω, flag (bad ω.1) ∂M.law) ≤ 23 / (2:ℝ)^(2*depth t) ∧
      ∀ x y : M.X, M.report L x = M.report L y →
        Same (2^depth t) (U.input x) (U.input y) ∧
        (¬ bad x → ¬ bad y → U.TightAt (2^depth t) x y) := by
  let := hm.prob
  obtain ⟨H,hH⟩ := U.packet_cost hm
  refine ⟨H,fun t ht => ?_⟩
  let B := 2^depth t
  obtain ⟨p,hp,ha,hb⟩ := prime_above (depth t)
  obtain ⟨m,hm',hl,hu⟩ := hash_prime (extra r t)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact m.Prime := ⟨hm'⟩
  let v (x : M.X) := atLast B p (U.input x)
  have hv (f : Point (GroupAt r p) → ℝ) : Measurable (fun ω : M.Trial => f (v ω.1)) :=
    (measurable_last B p f).comp (U.measurable_input.comp measurable_fst)
  obtain ⟨R,hR⟩ := ht.fixed_reports ha hb hl M.law (fun ω => v ω.1) hv
  obtain ⟨c₀,h₀,e₀⟩ := local_packet B p R.first (bitWidth r t) (bit_card hu)
  obtain ⟨c₁,h₁,e₁⟩ := local_packet B p R.second (bitWidth r t) (bit_card hu)
  obtain ⟨c₂,h₂,e₂⟩ := local_packet B p R.third (longWidth r t) (long_card r t)
  let c := fun i => ![c₀,c₁,c₂] (U.σ.symm i)
  refine ⟨U.pull c,fun x => R.fail (v x),hH t c ?_,hv (fun a => flag (R.fail a)),hR,?_⟩
  · intro i
    have o := Order3.of_perm U.σ
    rcases o.cases i with rfl|rfl|rfl
    · simpa [c,width,o.il] using h₀
    · simpa [c,width,o.jl] using h₁
    simpa [c,width] using h₂
  intro x y he
  have eq (i) : (![c₀,c₁,c₂] i).send (U.coord (U.σ i) x) =
      (![c₀,c₁,c₂] i).send (U.coord (U.σ i) y) := by
    have hh := congrFun he (U.σ i)
    change (c (U.σ i)).send (U.coord (U.σ i) x) = (c (U.σ i)).send (U.coord (U.σ i) y) at hh
    simpa only [c,Equiv.symm_apply_apply] using hh
  obtain ⟨s₀,f₀⟩ := e₀ _ _ (eq 0)
  obtain ⟨s₁,f₁⟩ := e₁ _ _ (eq 1)
  obtain ⟨s₂,f₂⟩ := e₂ _ _ (eq 2)
  have hs : Same B (U.input x) (U.input y) := ⟨U.support x,U.support y,s₀,s₁,s₂⟩
  exact ⟨hs,fun hx hy => ⟨p,ha,R.sound _ _ hx hy (hs.last_gap p) f₀ f₁ f₂⟩⟩

end ThreeSensors.Model.CycleFactor.Channels

end
