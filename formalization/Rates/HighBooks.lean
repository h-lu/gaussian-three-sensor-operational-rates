module

public import Rates.HighSelect

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


variable {m k : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]

structure Books (m : ℕ) (G H : Type) [AddCommGroup G] [AddCommGroup H] where
  A : Bits m → G
  W : Long m → G
  hash : Bits m → H
  bad : Sample m → Prop
  decodeS : ∀ x y, ¬ bad x → ¬ bad y →
    A x.1.1 - A x.1.2 - W x.2 = A y.1.1 - A y.1.2 - W y.2 → sums x = sums y
  decodeT : ∀ x y, ¬ bad x → ¬ bad y → sums x = sums y →
    hash x.1.1 + hash x.1.2 = hash y.1.1 + hash y.1.2 → A x.1.1 + A x.1.2 = A y.1.1 + A y.1.2

def Books.risk (B : Books m G H) := avg fun x => flag (B.bad x)

section
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
def bitOffset (U : Slots m → G) (a : Bits m) := project U (reduce p bit (atBit a))
def longOffset (U : Slots m → G) (w : Long m) :=
  project U (reduce p (fun d : Digit => -(2*(d.val:ℤ))) w)

theorem projS (U : Slots m → G) (x : Sample m) :
    bitOffset (p:=p) U x.1.1 - bitOffset (p:=p) U x.1.2 - longOffset (p:=p) U x.2 =
      project U (reduce p symVal (sums x)) := by
  rw [bitOffset,bitOffset,longOffset,← project_sub,← project_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply,reduce,sums,side_value,Int.cast_sub,Int.cast_add,Int.cast_neg,sub_neg_eq_add]

theorem projT (U : Slots m → G) (x : Sample m) :
    bitOffset (p:=p) U x.1.1 + bitOffset (p:=p) U x.1.2 =
      project U (reduce p sumVal (targets x)) := by
  rw [bitOffset,bitOffset,← project_add]
  congr 1
  funext i
  simp only [Pi.add_apply,reduce,targets,target_value,Int.cast_add]

variable {q : ℕ} [Fact q.Prime] [Module (ZMod q) H]
def books (U : Slots m → G) (V : Slots m → H) : Books m G H where
  A := bitOffset (p:=p) U
  W := longOffset (p:=p) U
  hash := bitOffset (p:=q) V
  bad x := rival probS (fun a => project U (reduce p symVal a)) (sums x) ∨
    rival (probT (sums x)) (fun a => project V (reduce q sumVal a)) (targets x)
  decodeS x y hx hy e := by
    rw [projS,projS] at e
    exact no_rival (not_or.mp hx).1 (not_or.mp hy).1 e
  decodeT x y hx hy hs e := by
    rw [projT,projT] at e ⊢
    have he := (not_or.mp hx).2
    rw [hs] at he
    have ht := no_rival he (not_or.mp hy).2 e
    rw [ht]

variable [Fintype G] [Fintype H]
theorem good_books (hp : 128 < p) (hq : 2 < q)
    (hc : 2^(67090*k) ≤ Fintype.card G) (hd : 2^(1130*k) ≤ Fintype.card H) :
    ∃ B : Books (1000*k) G H, B.risk ≤ 2 * tail k := by
  obtain ⟨U,hu⟩ := choose_S hp hc
  obtain ⟨V,hv⟩ := choose_T hq hd
  refine ⟨books (p:=p) (q:=q) U V,?_⟩
  unfold Books.risk
  simp only [books]
  refine (avg_mono fun x => flag_or _ _).trans ?_
  rw [avg_add,two_mul]
  exact add_le_add hu hv
end

end ThreeSensors.Projection

end
