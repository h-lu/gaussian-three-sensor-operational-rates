module

public import Rates.HighLists

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


abbrev Point (G : Type) := (G × G) × G
def gap {G : Type} [AddCommGroup G] (u : Point G) := u.1.1 + u.1.2 - u.2
def demand {G : Type} [AddCommGroup G] (u : Point G) := u.1.1 - u.1.2

structure Reports (G H : Type) [AddCommGroup G] (n l : ℕ) where
  first : G → Fin (n+1) × H
  second : G → Fin (n+1) × H
  third : G → Fin (l+1)
  fail : Point G → Prop
  sound : ∀ u v, ¬ fail u → ¬ fail v → gap u = gap v →
    first u.1.1 = first v.1.1 → second u.1.2 = second v.1.2 → third u.2 = third v.2 →
      demand u = demand v

namespace Books
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {m n l : ℕ}
    (B : Books m G H)
def invalid (a b : Option (Bits m)) (w : Option (Long m)) : Prop :=
  match a,b,w with
  | some x,some y,some z => B.bad ((x,y),z)
  | _,_,_ => True

theorem success {a b : Option (Bits m)} {w : Option (Long m)} (h : ¬ B.invalid a b w) :
    ∃ x : Sample m, a = some x.1.1 ∧ b = some x.1.2 ∧ w = some x.2 ∧ ¬ B.bad x := by
  rcases a with _|x <;> rcases b with _|y <;> rcases w with _|z <;> simp only [invalid,not_true] at h
  exact ⟨((x,y),z),rfl,rfl,rfl,h⟩

def tag (a : Option (Bits m)) := (a.map B.hash).getD 0

variable (X Y : Probe B.A n) (Z : Probe B.W l)
def reports : Reports G H n l where
  first x := (X.index x,B.tag (X.pick x))
  second y := (Y.index (-y),B.tag (Y.pick (-y)))
  third := Z.index
  fail u := B.invalid (X.pick u.1.1) (Y.pick (-u.1.2)) (Z.pick u.2)
  sound u v hu hv hg ha hb hc := by
    obtain ⟨a,ha₁,ha₂,ha₃,ha'⟩ := B.success hu
    obtain ⟨b,hb₁,hb₂,hb₃,hb'⟩ := B.success hv
    have hx := X.offset _ _ _ _ (congrArg Prod.fst ha) ha₁ hb₁
    have hy := Y.offset _ _ _ _ (congrArg Prod.fst hb) ha₂ hb₂
    have hz := Z.offset _ _ _ _ hc ha₃ hb₃
    have hs := B.decodeS a b ha' hb' (by
      unfold gap at hg
      linear_combination (norm:=abel) hg - hx + hy + hz)
    have h₁ : B.hash a.1.1 = B.hash b.1.1 := by
      have he := congrArg Prod.snd ha
      simp only [ha₁,hb₁] at he
      exact he
    have h₂ : B.hash a.1.2 = B.hash b.1.2 := by
      have he := congrArg Prod.snd hb
      simp only [ha₂,hb₂] at he
      exact he
    have ht := B.decodeT a b ha' hb' hs (congrArg₂ (· + ·) h₁ h₂)
    unfold demand
    linear_combination (norm:=abel) hx + hy + ht

end Books

end ThreeSensors.Projection

end
