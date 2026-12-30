module

public import Rates.Motions

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun


open FD
section
variable {Ω : Type*} {M : Model} {q : ℚ} {i j l : Sensor} {C K : Ω → Type} {m : Ω → ℕ}

structure Layout (R : M.FiniteRun Ω) (o : Order3 i j l)
    (P : ∀ t, C t → Setoid (M.Change q (m t) i))
    (Q : ∀ t, C t → Setoid (M.Change q (m t) j)) where
  e : ∀ t, R.D.I t ≃ C t × (M.Change q (m t) i × M.Change q (m t) j) × K t
  he : ∀ t x y, center (e t) x y → R.D.x t x - R.D.x t y = M.move q o
    (BoxPoint.val (R.D.n t) (e t x).2.1.1 - BoxPoint.val (R.D.n t) (e t y).2.1.1,
     BoxPoint.val (R.D.n t) (e t x).2.1.2 - BoxPoint.val (R.D.n t) (e t y).2.1.2)
  hm : ∀ t, (R.D.n t:ℝ) - m t ≤ R.D.w t
  fst : ∀ t x y, (e t x).1 = (e t y).1 →
    (R.msg i t x y ↔ P t (e t x).1 (e t x).2.1.1 (e t y).2.1.1)
  snd : ∀ t x y, (e t x).1 = (e t y).1 →
    (R.msg j t x y ↔ Q t (e t x).1 (e t x).2.1.2 (e t y).2.1.2)

end

namespace Layout

open FD
variable {Ω : Type*} {M : Model} {q : ℚ} {i j l : Sensor} {C K : Ω → Type}
  [∀ t, Fintype (C t)] [∀ t, Fintype (K t)] [∀ t, Nonempty (C t)] [∀ t, Nonempty (K t)]
  {m : Ω → ℕ} {o : Order3 i j l} {R : M.FiniteRun Ω}
  {P : ∀ t, C t → Setoid (M.Change q (m t) i)}
  {Q : ∀ t, C t → Setoid (M.Change q (m t) j)}
  (E : R.Layout (K:=K) o P Q) (hq : M.Exception q)

@[instance_reducible] def L : R.D.Label := fun t => center (E.e t)

def U (t) (x : R.D.I t) := hq.value i (BoxPoint.val (R.D.n t) (E.e t x).2.1.1)
def V (t) (x : R.D.I t) := hq.value j (BoxPoint.val (R.D.n t) (E.e t x).2.1.2)
def X (t) (c : C t) := hq.draw i (R.D.n t) (P t c)
def Y (t) (c : C t) := hq.draw j (R.D.n t) (Q t c)

include E hq
theorem within : R.D.Within (M.foot (M.panel q i j l)) E.L := by
  apply ThreeSensors.Frame.within_box _ (hq.move_inj o) (M.move_le q o) _ E.e E.he E.hm
  rw [M.dim_foot (M.panel_le o hq),M.dim_panel o]
  rfl

omit [∀ t, Fintype (C t)] [∀ t, Fintype (K t)] [∀ t, Nonempty (C t)] [∀ t, Nonempty (K t)] in
theorem tracksU : hq.Tracks i E.L (E.U hq) := by
  intro t x y he
  rw [E.he _ _ _ he,hq.move_parts o,hq.probe_eq,M.supply_i,map_sub,map_sub]
  rfl

omit [∀ t, Fintype (C t)] [∀ t, Fintype (K t)] [∀ t, Nonempty (C t)] [∀ t, Nonempty (K t)] in
theorem tracksV : hq.Tracks j E.L (E.V hq) := by
  intro t x y he
  rw [E.he _ _ _ he,hq.move_parts o,hq.probe_eq,M.supply_j,map_sub,map_sub]
  rfl

theorem local_sample :
    R.Measured (M.panel q i j l) (hq.hide i j l 1 0) (R.msg i)
      (fun t => avg (fun c => (hq.draw i (R.D.n t) (P t c)).ent)) := by
  have hu := E.within hq
  have hh := hq.track_one o hu (E.tracksU hq)
  have ha := M.panel_le o hq
  refine R.measured ha (inf_le_left.trans ha) hu (R.fixed_sub _ bot_le) hh.near ?_ ?_
  · rw [hq.hide_dim o one_ne_zero]
    exact hh.upper
  intro t
  let f := hq.digit i (m:=m t) (R.D.n t)
  have ht := h_center (E.e t) (Setoid.ker fun x => f (E.e t x).2.1.1) (R.msg i t)
    (fun _ => Setoid.ker (fun z => f z.1))
    (fun c => (P t c).prod ⊤)
    (fun _ _ _ => Iff.rfl)
    (fun x y he => ⟨fun hz => ⟨(E.fst t x y he).mp hz,trivial⟩,fun hz => (E.fst t x y he).mpr hz.1⟩)
  simp only [h_fst] at ht
  exact ht.symm

theorem other_sample :
    R.Measured (M.panel q j i l) (hq.hide j i l 1 0) (R.msg j)
      (fun t => avg (fun c => (hq.draw j (R.D.n t) (Q t c)).ent)) := by
  have hu := E.within hq
  rw [← M.panel_swap q i j l] at hu
  have hh := hq.track_one o.swap hu (E.tracksV hq)
  have ha := M.panel_le o.swap hq
  refine R.measured ha (inf_le_left.trans ha) hu (R.fixed_sub _ bot_le) hh.near ?_ ?_
  · rw [hq.hide_dim o.swap one_ne_zero]
    exact hh.upper
  intro t
  let f := hq.digit j (m:=m t) (R.D.n t)
  have ht := h_center (E.e t) (Setoid.ker fun x => f (E.e t x).2.1.2) (R.msg j t)
    (fun _ => Setoid.ker (fun z => f z.2))
    (fun c => (⊤ : Setoid (M.Change q (m t) i)).prod (Q t c))
    (fun _ _ _ => Iff.rfl)
    (fun x y he => ⟨fun hz => ⟨trivial,(E.snd t x y he).mp hz⟩,fun hz => (E.snd t x y he).mpr hz.2⟩)
  simp only [h_snd] at ht
  exact ht.symm

end Layout

end ThreeSensors.Model.FiniteRun

end
