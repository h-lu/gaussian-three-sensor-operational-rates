module

public import Rates.Uncertain

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


open Real FD

def gridFee (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  log 2 * (((finrank ℝ (V ⧸ (⊥ : Submodule ℝ V)):ℝ)+1) * (1 + 6))

theorem gridFee_pos (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    0 ≤ gridFee V := by have := log_two_pos; unfold gridFee; positivity

theorem shifted_prior {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (n : ℕ)
    (x : I → V) (z : J → V) :
    H (grid n (fun i => off ⊥ (x i))) ≤
      H (grid n (fun u : I × J => off ⊥ (x u.1 + z u.2))) + gridFee V := by
  let P := grid n (fun u : I × J => off ⊥ (x u.1))
  let L := (⊤ : Setoid I).prod (⊥ : Setoid J)
  let Q := grid n (fun u : I × J => off ⊥ (x u.1 + z u.2))
  have he : h P L = H (grid n (fun i => off ⊥ (x i))) :=
    (h_fst (fun i : I => Quantize.round ((2:ℝ)^n • off ⊥ (x i))) ⊤ (⊥ : Setoid J)).trans (h_top _)
  have hn : h P (Q ⊓ L) ≤ gridFee V := by
    apply h_near (fun u : I × J => off ⊥ (x u.1)) (Q ⊓ L) n (K:=1)
    intro u v huv
    have hx := grid_close (n:=n) (X:=fun w : I × J => off ⊥ (x w.1 + z w.2)) huv.1
    rwa [map_add,map_add,show u.2 = v.2 from huv.2.2,add_sub_add_right_eq_sub] at hx
  rw [← he]
  exact (h_triangle P Q L).trans (add_le_add (h_le_H _ _) hn)

namespace Model

structure BaseSample (M : Model) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  x : I → M.X
  c : M.Policy
  s : Seeds
  b : ℕ
  n : ℕ
  hb : b ≤ n
  good : Set M.X
  words : M.LocalAt c s n good
  δ : ℝ
  hδ : 0 ≤ δ
  full : n * log 2 * finrank ℝ M.X ≤ FD.H (grid n (fun i => off ⊥ (x i))) + δ

attribute [instance] BaseSample.fin BaseSample.ne

namespace BaseSample
variable {M : Model} (X : M.BaseSample) {J : Type}
def input (f : J → M.X) (u : X.I × J) := X.x u.1 + f u.2
def paid [Fintype J] (f : J → M.X) (a : Sensor) :=
  log 2 * avg (fun u => M.bits X.c a (X.input f u,X.s))

def charge [Fintype J] (f : J → M.X) :=
  avg (fun u => M.loadAt X.c X.s X.b X.good (X.input f u))

theorem cost_paid [Fintype J] (f : J → M.X) (p : Triple) :
    cost p (X.paid f) = avg (fun u => M.paidTrial p X.c (X.input f u,X.s)) := by
  simp only [cost,paid,paidTrial,avg,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem charge_pos [Fintype J] [Nonempty J] (f : J → M.X) : 1 ≤ X.charge f := by
  have hh := avg_mono (fun u => M.load_one X.c X.s X.b X.good (X.input f u))
  rwa [avg_const] at hh

variable {Ω : Type*} {K : Ω → Type} [∀ t, Fintype (K t)] [∀ t, Nonempty (K t)]
  (B : Ω → M.BaseSample) (f : ∀ t, K t → M.X) (w : Ω → ℝ)
  (hw : ∀ t, (B t).charge (f t) ≤ w t)
  (hd : ∀ t, (B t).δ + gridFee M.X ≤ w t)

def shiftedFrame (hw : ∀ t, (B t).charge (f t) ≤ w t)
    (hd : ∀ t, (B t).δ + gridFee M.X ≤ w t) : ThreeSensors.Frame Ω M.X where
  I t := (B t).I × K t
  x t := (B t).input (f t)
  n t := (B t).n
  b t := (B t).b
  hb t := (B t).hb
  w := w
  pos t := ((B t).charge_pos (f t)).trans (hw t)
  first t := (avg_mono (fun u => (M.penalty_norm (B t).c (B t).b
    ((B t).input (f t) u,(B t).s)).trans (M.penalty_le_load _ _ _ (B t).good _))).trans (hw t)
  prior t := by
    have he := shifted_prior (B t).n (B t).x (f t)
    unfold input
    linarith [(B t).full,hd t]

def shiftedRun (hw : ∀ t, (B t).charge (f t) ≤ w t)
    (hd : ∀ t, (B t).δ + gridFee M.X ≤ w t) : M.FiniteRun Ω where
  D := shiftedFrame B f w hw hd
  msg a t := Setoid.ker fun u => M.messages (B t).c ((B t).input (f t) u,(B t).s) a
  rate a t := (B t).paid (f t) a
  pay a t := H_word ((B t).c.prefixFree a) ((B t).c.nonemptyWords a)
    (fun u => (B t).c.send_mem a (M.reading a ((B t).input (f t) u),(B t).s.1 a))
  fixed a := by
    have := log_two_pos
    refine ⟨2*log 2,by positivity,fun t => ?_⟩
    apply (M.h_locate (B t).c (B t).s (B t).words ((B t).input (f t)) (B t).b a).trans
    change log 2 * (1 + (B t).charge (f t)) ≤ 0 + 2 * log 2 * w t
    have hh := (B t).charge_pos (f t)
    nlinarith [hw t]
  recover := by
    refine ⟨fun t u => (B t).c.decode (M.messages (B t).c ((B t).input (f t) u,(B t).s),
      (B t).s.2),?_,?_⟩
    · intro t i j hij
      let W := fun u => M.messages (B t).c ((B t).input (f t) u,(B t).s)
      have he : W i = W j := funext fun a =>
        (show (⨅ b, Setoid.ker (fun u => W u b)) ≤ Setoid.ker (fun u => W u a) from iInf_le _ a) hij
      exact congrArg (fun z => (B t).c.decode (z,(B t).s.2)) he
    intro t
    refine le_trans (avg_mono fun u => ?_) (hw t)
    rw [norm_sub_rev]
    exact (M.penalty_error _ _ ((B t).input (f t) u,(B t).s)).trans
      (M.penalty_le_load _ _ _ _ _)
end BaseSample
end Model

end ThreeSensors

end
