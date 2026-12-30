module

public import Rates.ResidualRanks

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


open MeasureTheory
def joins (L R : M.Codes) : M.Codes := fun i => (L i).append (R i)

def Budget (L : M.Codes) (a : Triple) : Prop :=
  M.FiniteLengths (M.policy L) ∧ ∀ i, M.lengths (M.policy L) i ≤ a i

variable {M} {L R : M.Codes} {a b : Triple}
theorem report_join {x y : M.X} :
    M.report (M.joins L R) x = M.report (M.joins L R) y ↔
      M.report L x = M.report L y ∧ M.report R x = M.report R y := by
  simp only [funext_iff,report,joins,LocalCode.append_eq_iff,forall_and]

theorem Budget.mono (hl : M.Budget L a) (h : a ≤ b) : M.Budget L b :=
  ⟨hl.1,fun i => (hl.2 i).trans (h i)⟩

theorem Budget.join (hl : M.Budget L a) (hr : M.Budget R b) :
    M.Budget (M.joins L R) (a+b) := by
  have he (i : Sensor) :
      M.bits (M.policy (M.joins L R)) i = M.bits (M.policy L) i + M.bits (M.policy R) i := by
    funext ω
    change (↑(((L i).send (M.reading i ω.1) ++ (R i).send (M.reading i ω.1)).length) : ℝ) = _
    rw [List.length_append,Nat.cast_add];rfl
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [he]
    exact (hl.1 i).add (hr.1 i)
  rw [lengths,he,integral_add' (hl.1 i) (hr.1 i)]
  exact add_le_add (hl.2 i) (hr.2 i)

def linearBudget (a : Triple) (b K : ℝ) : Triple := fun i => a i * b + K

structure Modification (M : Model) (D : ℝ) where
  g : ∀ i, Vec (M.m i) → Vec (M.m i)
  meas : ∀ i, Measurable (g i)
  size : ∀ i x, ‖g i (M.reading i x)‖ ≤ D * (‖x‖ + 1)

def unchanged (M : Model) : M.Modification 1 where
  g _ := id
  meas _ := measurable_id
  size i x := by
    rw [one_mul]
    exact (norm_le_pi_norm x.val i).trans (le_add_of_nonneg_right zero_le_one)

def Serves {D : ℝ} (G : M.Modification D) (L : M.Codes) (b : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : M.X, M.report L x = M.report L y → ∀ z : M.X,
    (∀ i, M.reading i z = G.g i (M.reading i x) - G.g i (M.reading i y)) →
      (2:ℝ)^b * ‖M.F z‖ ≤ ε

theorem Serves.id {b : ℕ} {ε : ℝ} (hs : M.Serves M.unchanged L b ε)
    {x y : M.X} (h : M.report L x = M.report L y) :
    (2:ℝ)^b * ‖M.F x - M.F y‖ ≤ ε := by
  rw [← map_sub]
  exact hs x y h _ (fun i => map_sub _ _ _)

theorem Valid.linear_growth (hm : M.Valid) {d : ℕ} (Y : M.X → Coords d)
    (hy : Measurable Y) {D : ℝ} (h : ∀ x, ‖Y x‖ ≤ D * (‖x‖+1)) :
    Integrable (fun ω : M.Trial => ‖Y ω.1‖) M.law ∧
    (∫ ω, ‖Y ω.1‖ ∂M.law) ≤ D * ((∫ ω, ‖ω.1‖ ∂M.law)+1) := by
  let := hm.prob
  have hi : Integrable (fun ω : M.Trial => ‖ω.1‖) M.law :=
    hm.2.2.1.norm.comp_fst seedLaw
  have hi' := (hi.add (integrable_const (1:ℝ))).const_mul D
  have hh : Integrable (fun ω : M.Trial => ‖Y ω.1‖) M.law := hi'.mono'
    (hy.norm.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (norm_nonneg _)];exact h _)
  refine ⟨hh,(integral_mono hh hi' (fun ω => h ω.1)).trans_eq ?_⟩
  rw [integral_const_mul,integral_add' hi (integrable_const (1:ℝ))]
  simp

end ThreeSensors.Model

end
