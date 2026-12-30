module

public import Rates.Layout

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun.Layout


open FD
variable {Ω : Type*} {M : Model} {q : ℚ} {i j l : Sensor} {C K : Ω → Type}
  [∀ t, Fintype (C t)] [∀ t, Fintype (K t)] [∀ t, Nonempty (C t)] [∀ t, Nonempty (K t)]
  {m : Ω → ℕ} {o : Order3 i j l} {R : M.FiniteRun Ω}
  {P : ∀ t, C t → Setoid (M.Change q (m t) i)}
  {Q : ∀ t, C t → Setoid (M.Change q (m t) j)}
  (E : R.Layout (K:=K) o P Q) (hq : M.Exception q)

include E hq

theorem joint_sample :
    R.Measured (M.panel q i j l) (hq.blank i j l) (R.duo i j)
      (fun t => avg (fun c => (hq.draw i (R.D.n t) (P t c)).ent) +
        avg (fun c => (hq.draw j (R.D.n t) (Q t c)).ent)) := by
  have hu := E.within hq
  have hh := hq.track_two o hu (E.tracksU hq) (E.tracksV hq)
  have ha := M.panel_le o hq
  refine R.measured ha (inf_le_left.trans (inf_le_left.trans ha)) hu
    (R.duo_bot _ _) hh.near ?_ ?_
  · rw [hq.blank_dim o]
    exact hh.upper
  intro t
  let f := hq.digit i (m:=m t) (R.D.n t)
  let g := hq.digit j (m:=m t) (R.D.n t)
  have ht := h_center (E.e t)
    (Setoid.ker (fun x => f (E.e t x).2.1.1) ⊓ Setoid.ker (fun x => g (E.e t x).2.1.2))
    (R.duo i j t) (fun _ => (Setoid.ker f).prod (Setoid.ker g))
    (fun c => (P t c).prod (Q t c)) (fun _ _ _ => Iff.rfl)
    (fun x y he => and_congr (E.fst t x y he) (E.snd t x y he))
  simp only [h_prod,avg_add] at ht
  exact ht.symm

theorem form_sample {a : ℚ} (ha' : a ≠ 0) (b : ℚ) :
    R.Measured (M.panel q i j l) (hq.hide i j l a b) (R.duo i j)
      (fun t => avg (fun c => ((hq.draw i (R.D.n t) (P t c)).linearForm
        (hq.draw j (R.D.n t) (Q t c)) a b).ent)) := by
  have hu := E.within hq
  have hh := hq.track_form o hu (E.tracksU hq) (E.tracksV hq) a b
  have ha := M.panel_le o hq
  refine R.measured ha (inf_le_left.trans ha) hu (R.duo_bot _ _) hh.near ?_ ?_
  · rw [hq.hide_dim o ha']
    exact hh.upper
  intro t
  let f := hq.digit i (m:=m t) (R.D.n t)
  let g := hq.digit j (m:=m t) (R.D.n t)
  have ht := h_center (E.e t)
    (Setoid.ker fun x => (a:ℝ) • f (E.e t x).2.1.1 + (b:ℝ) • g (E.e t x).2.1.2)
    (R.duo i j t) (fun _ => Setoid.ker fun x => (a:ℝ) • f x.1 + (b:ℝ) • g x.2)
    (fun c => (P t c).prod (Q t c)) (fun _ _ _ => Iff.rfl)
    (fun x y he => and_congr (E.fst t x y he) (E.snd t x y he))
  exact ht.symm

theorem near_sample :
    Allow R.D.w (fun t => avg (fun c => (hq.draw i (R.D.n t) (P t c)).diffGain
      (hq.draw j (R.D.n t) (Q t c)))) (R.slack q i) := by
  have hi := R.near_value o hq (E.local_sample hq) (E.joint_sample hq)
    (E.form_sample hq one_ne_zero (-1))
  simpa only [Draw.linearForm,Rat.cast_neg,Rat.cast_one,Draw.times_one,Draw.times_neg,
    Draw.sub_swap (hq.draw i _ _),Draw.diffGain,avg_sub] using hi

theorem far_sample (S : M.FiniteRun Ω)
    (hw : R.D.w = S.D.w) (hs : R.D.scale = S.D.scale)
    (hi : R.SameLocal S i) (hj : R.SameLocal S j) :
    Allow R.D.w (fun t => avg (fun c => (hq.draw i (R.D.n t) (P t c)).ent) +
      avg (fun c => (hq.draw j (R.D.n t) (Q t c)).ent) -
      avg (fun c => ((hq.draw i (R.D.n t) (P t c)).linearForm
        (hq.draw j (R.D.n t) (Q t c)) (coeff q i) (coeff q j)).ent))
      (fun t => R.offset q t + S.waste t) :=
  R.far_value o hq S hw hs hi hj (E.joint_sample hq)
    (E.form_sample hq (M.coeff_ne hq i) (coeff q j))

end ThreeSensors.Model.FiniteRun.Layout

end
