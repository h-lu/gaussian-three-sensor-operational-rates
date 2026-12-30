module

public import Rates.Locations

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.BaseSample


variable {M : Model} {Ω : Type*} {K : Ω → Type} [∀ t, Fintype (K t)] [∀ t, Nonempty (K t)]
  (B : Ω → M.BaseSample) (f : ∀ t, K t → M.X) (w : Ω → ℝ)
  (hf : ∀ t, (B t).charge (f t) ≤ w t)
  (hd : ∀ t, (B t).δ + gridFee M.X ≤ w t)
  {C J : Ω → Type} {m : Ω → ℕ} {q : ℚ} {i j l : Sensor} (o : Order3 i j l)
  (e : ∀ t, (B t).I × K t ≃ C t × (M.Change q (m t) i × M.Change q (m t) j) × J t)
  (a : ∀ t, C t → M.Change q (m t) i → M.X)
  (b : ∀ t, C t → M.Change q (m t) j → M.X)

def realize (y : ∀ t, C t → M.X)
    (he : ∀ t x, (B t).input (f t) x = y t (e t x).1 + M.move q o
      (BoxPoint.val (B t).n (e t x).2.1.1,BoxPoint.val (B t).n (e t x).2.1.2))
    (hm : ∀ t, ((B t).n:ℝ) - m t ≤ w t)
    (hi : ∀ t x, M.reading i ((B t).input (f t) x) = M.reading i (a t (e t x).1 (e t x).2.1.1))
    (hj : ∀ t x, M.reading j ((B t).input (f t) x) = M.reading j (b t (e t x).1 (e t x).2.1.2)) :
    (shiftedRun B f w hf hd).Layout (C:=C) (K:=J) (q:=q) (m:=m) o
      (fun t c => Setoid.ker fun r => M.messages (B t).c (a t c r,(B t).s) i)
      (fun t c => Setoid.ker fun r => M.messages (B t).c (b t c r,(B t).s) j) where
  e := e
  he t := by
    suffices (∀ x z : (B t).I × K t, (e t x).1 = (e t z).1 →
      (B t).input (f t) x - (B t).input (f t) z = M.move q o
      (BoxPoint.val (B t).n (e t x).2.1.1 - BoxPoint.val (B t).n (e t z).2.1.1,
       BoxPoint.val (B t).n (e t x).2.1.2 - BoxPoint.val (B t).n (e t z).2.1.2)) from this
    intro x z hx
    rw [he,he,hx,add_sub_add_left_eq_sub,← map_sub]
    rfl
  hm := hm
  fst t := by
    let W := fun u => (B t).c.send i (u,(B t).s.1 i)
    suffices (∀ x z : (B t).I × K t, (e t x).1 = (e t z).1 →
      (W (M.reading i ((B t).input (f t) x)) = W (M.reading i ((B t).input (f t) z)) ↔
      W (M.reading i (a t (e t x).1 (e t x).2.1.1)) = W (M.reading i (a t (e t x).1 (e t z).2.1.1)))) from this
    intro x z hx
    rw [hi,hi,hx]
  snd t := by
    let W := fun u => (B t).c.send j (u,(B t).s.1 j)
    suffices (∀ x z : (B t).I × K t, (e t x).1 = (e t z).1 →
      (W (M.reading j ((B t).input (f t) x)) = W (M.reading j ((B t).input (f t) z)) ↔
      W (M.reading j (b t (e t x).1 (e t x).2.1.2)) = W (M.reading j (b t (e t x).1 (e t z).2.1.2)))) from this
    intro x z hx
    rw [hj,hj,hx]

end ThreeSensors.Model.BaseSample

end
