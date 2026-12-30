module

public import Rates.Shakes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.BaseSample


variable {M : Model} {Ω : Type*} {K : Ω → Type} [∀ t, Fintype (K t)] [∀ t, Nonempty (K t)]
  (B : Ω → M.BaseSample) (f g : ∀ t, K t → M.X) (w : Ω → ℝ)
  (hf : ∀ t, (B t).charge (f t) ≤ w t) (hg : ∀ t, (B t).charge (g t) ≤ w t)
  (hd : ∀ t, (B t).δ + gridFee M.X ≤ w t)
  (e : ∀ t, ((B t).I × K t) ≃ ((B t).I × K t))

theorem shift_slack
    (he : ∀ t a, (B t).input (f t) a = (B t).input (g t) (e t a)) (q : ℚ) (k : Sensor) :
    (shiftedRun B f w hf hd).slack q k = (shiftedRun B g w hg hd).slack q k := by
  refine FiniteRun.same_slack (shiftedRun B f w hf hd) (shiftedRun B g w hg hd) e
    (Eq.refl (fun t => (B t).n))
    (fun a t (x y : (B t).I × K t) => ?_) he q k
  let P := fun z => M.messages (B t).c (z,(B t).s) a
  change P ((B t).input (f t) x) = P ((B t).input (f t) y) ↔
    P ((B t).input (g t) (e t x)) = P ((B t).input (g t) (e t y))
  rw [he,he]

theorem shift_local (k : Sensor)
    (he : ∀ t a, M.reading k ((B t).input (f t) a) = M.reading k ((B t).input (g t) (e t a))) :
    (shiftedRun B f w hf hd).SameLocal (shiftedRun B g w hg hd) k := by
  refine FiniteRun.same_local (shiftedRun B f w hf hd) (shiftedRun B g w hg hd)
    e (Eq.refl (fun t => (B t).n)) (Eq.refl w)
    (Eq.refl (fun t => (B t).b * Real.log 2)) k
    (fun t (x y : (B t).I × K t) => ?_) he
  let P := fun z => (B t).c.send k (z,(B t).s.1 k)
  change (P (M.reading k ((B t).input (f t) x)) = P (M.reading k ((B t).input (f t) y))) ↔
    P (M.reading k ((B t).input (g t) (e t x))) = P (M.reading k ((B t).input (g t) (e t y)))
  rw [he,he]

end ThreeSensors.Model.BaseSample

end
