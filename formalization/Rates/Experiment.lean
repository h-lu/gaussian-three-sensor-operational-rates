module

public import Rates.PlayMarks
public import Rates.Shifted

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis


variable {M : Model} {σ : Equiv.Perm Sensor} (T : M.TestBasis σ)


open Cross FD Real

structure Experiment (T : M.TestBasis σ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  x : I → M.X
  c : M.Policy
  s : Seeds
  n : ℕ
  l : ℕ
  b : ℕ
  hl : l ≤ n
  hn : n ≤ b
  δ : ℝ
  hδ : 0 ≤ δ
  full : n * log 2 * finrank ℝ M.X ≤ FD.H (grid n (fun i => off ⊥ (x i))) + δ

attribute [instance] Experiment.fin Experiment.ne

namespace Experiment

variable {T} (X : T.Experiment)
abbrev Ω := X.I × Index M σ X.l

def run (u : X.Ω) := Scale.trial T X.s (X.x u.1) X.n u.2
def fee := X.δ + gridFee M.X + avg (fun u => M.penalty X.c X.b (X.run u))
def msg : Setoid X.Ω := Setoid.ker fun u => M.messages X.c (X.run u)
def paid := avg fun u => M.paidTrial 1 X.c (X.run u)

theorem fee_le {f : X.Ω → ℝ} (h : ∀ u, f u ≤ M.penalty X.c X.b (X.run u)) :
    avg f ≤ X.fee :=
  (avg_mono h).trans (le_add_of_nonneg_left (add_nonneg X.hδ (gridFee_pos _)))

theorem one_le : 1 ≤ X.fee := by
  simpa using X.fee_le (f:=fun _ => 1) fun _ => M.penalty_one _ _ _

theorem delta_le : X.δ + gridFee M.X ≤ X.fee :=
  le_add_of_nonneg_right (avg_nonneg fun _ => zero_le_one.trans (M.penalty_one _ _ _))

theorem pay : FD.H X.msg ≤ X.paid := by
  let P := fun a : Sensor => Setoid.ker (fun u => M.messages X.c (X.run u) a)
  have hl : P 0 ⊓ P 1 ⊓ P 2 ≤ X.msg := by
    intro u v h
    apply funext
    intro a
    fin_cases a
    · exact h.1.1
    · exact h.1.2
    exact h.2
  have hu (a : Sensor) : FD.H (P a) ≤ log 2 * avg (fun u => M.bits X.c a (X.run u)) :=
    H_word (X.c.prefixFree a) (X.c.nonemptyWords a)
      (fun u => X.c.send_mem a (M.reading a (X.run u).1,X.s.1 a))
  simp only [paid,paidTrial,cost,Fin.sum_univ_three,Pi.one_apply,one_mul,avg_mul,avg_add]
  linarith only [H_anti hl,H_subadd (P 0 ⊓ P 1) (P 2),H_subadd (P 0) (P 1),hu 0,hu 1,hu 2]

variable (T)

def frame : ThreeSensors.Frame T.Experiment M.X where
  I X := X.Ω
  x X u := (X.run u).1
  n X := X.n
  b X := X.n
  hb _ := le_rfl
  w X := X.fee
  pos X := X.one_le
  first X := X.fee_le fun _ => M.penalty_norm _ _ _
  prior X := by
    have hs := shifted_prior X.n X.x (T.shifts (l:=X.l) X.n)
    refine X.full.trans ((add_le_add_left hs X.δ).trans ?_)
    rw [add_assoc,add_comm (gridFee M.X)]
    exact add_le_add le_rfl X.delta_le

theorem recover : (frame T).Recover msg M.F := by
  refine ⟨fun X u => X.c.decode (M.messages X.c (X.run u),X.s.2),?_,?_⟩
  · intro X i j h
    exact congrArg (fun w => X.c.decode (w,X.s.2)) h
  intro X
  apply X.fee_le
  intro u
  rw [norm_sub_rev]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (M.penalty_error X.c X.b (X.run u))
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) X.hn

theorem prior (hm : M.Valid) :
    Allow fee (fun X : T.Experiment => X.n * log 2 * M.s +
      h X.msg ((frame T).view M.F.ker X)) paid := by
  have hr : dimR (⊤ : Submodule ℝ M.X) - dimR M.F.ker = M.s := by
    have he := dimR_map M.F ⊤
    rw [Submodule.map_top,LinearMap.range_eq_top.mpr hm.2.2.2.2.2,top_inf_eq] at he
    rw [← he,add_sub_cancel_right]
    simp [dimR,Vec]
  obtain ⟨K,hK,h⟩ := (frame T).target msg M.F (recover T) ⊤
  refine ⟨K,hK,fun X => ?_⟩
  have ht := h X
  rw [top_inf_eq,hr] at ht
  exact ht.trans (add_le_add ((h_le_H _ _).trans X.pay) le_rfl)

end Experiment

end ThreeSensors.Model.TestBasis

end
