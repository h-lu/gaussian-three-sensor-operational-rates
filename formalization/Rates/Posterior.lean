module

public import Rates.NetSlack

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun


variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)

open FD

def Measured (A B : M.Family) (P : R.D.Label) (z : Ω → ℝ) : Prop :=
  Alike R.D.w z (fun t => R.D.fine t * (dimR A - dimR B) -
    (R.D.info P (M.foot A) t - R.D.info P (M.foot B) t))

theorem measured {A B : M.Family} {P L Q : R.D.Label} {z : Ω → ℝ}
    (ha : A ≤ M.Y) (hb : B ≤ M.Y) (hL : R.D.Within (M.foot A) L)
    (hp : Allow R.D.w (R.D.info P ⊥) 0)
    (hn : Allow R.D.w (ThreeSensors.Frame.cond (R.D.view (M.foot B)) (fun t => Q t ⊓ L t)) 0)
    (hu : Allow R.D.w (ThreeSensors.Frame.cond Q L) (fun t => R.D.fine t * (dimR A - dimR B)))
    (hz : ∀ t, z t = h (Q t) (P t ⊓ L t)) : R.Measured A B P z := by
  rw [← M.dim_foot ha,← M.dim_foot hb] at hu
  have hh := hL.change hp hn hu
  rw [M.dim_foot ha,M.dim_foot hb] at hh
  exact (Alike.of_eq hz).trans hh

def offset (q : ℚ) (t : Ω) := (R.D.fine t - R.D.scale t) * M.rankLetter q

variable {i j l : Sensor} {q : ℚ} (o : Order3 i j l) (h : M.Exception q)
include o

theorem local_value {z : Ω → ℝ}
    (hz : R.Measured (M.panel q i j l) (h.hide i j l 1 0) (R.msg i) z) :
    Alike R.D.w z (fun t => R.offset q t + R.step q t + R.slack q i t) := by
  have ha := M.panel_le o h
  have hb := M.small_net_le.trans M.N_le
  have hd : h.hide i j l 1 0 ≤ M.Y := inf_le_left.trans ha
  have hn := (M.narrow_le q).trans M.N_le
  have hi : Alike R.D.w (R.single i (M.panel q i j l)) (R.single i (M.narrow q)) := by
    exact ⟨R.single_proj ha hn (M.panel_proj o q).le,R.single_proj hn ha (M.panel_proj o q).ge⟩
  have he := (h.left_proj o).trans (M.proj_net _ o).symm
  have hj : Alike R.D.w (R.single i (h.hide i j l 1 0)) (R.single i (M.net M.small)) :=
    ⟨R.single_proj hd hb he.le,R.single_proj hb hd he.ge⟩
  apply Alike.trans hz
  refine (hj.sub hi).imp fun t => ?_
  rw [h.hide_dim o one_ne_zero,add_assoc,← R.slack_eq h]
  unfold psi offset single
  rw [M.proj_net _ o]
  have he' := h.dim_field i
  unfold fieldAt at he'
  linarith [congrArg (R.D.scale t * ·) he']

variable {x y z : Ω → ℝ}

theorem forms_value {a b : ℚ} (ha : a ≠ 0)
    (hp : R.Measured (M.panel q i j l) (h.blank i j l) (R.duo i j) (fun t => x t + y t))
    (hz : R.Measured (M.panel q i j l) (h.hide i j l a b) (R.duo i j) z) :
    Alike R.D.w (fun t => x t + y t - z t)
      (fun t => R.offset q t + R.potential i j (h.hide i j l a b) t -
        R.potential i j (h.blank i j l) t) := by
  unfold Measured at hp hz
  refine (hp.sub hz).imp fun t => ?_
  unfold potential pairInfo offset
  rw [h.hide_dim o ha,h.blank_dim o]
  linarith [congrArg (R.D.scale t * ·) (h.hide_dim o ha b),
    congrArg (R.D.scale t * ·) (h.blank_dim o)]

theorem near_value
    (hx : R.Measured (M.panel q i j l) (h.hide i j l 1 0) (R.msg i) x)
    (hp : R.Measured (M.panel q i j l) (h.blank i j l) (R.duo i j) (fun t => x t + y t))
    (hz : R.Measured (M.panel q i j l) (h.hide i j l 1 (-1)) (R.duo i j) z) :
    Allow R.D.w (fun t => z t - y t) (R.slack q i) := by
  refine ((((R.forms_value o h one_ne_zero hp hz).ge).add (R.close_step o h)).add
    (R.local_value o h hx).le).imp fun t => ?_
  linarith

omit o in
theorem local_equiv {A B : M.Family} {k : Sensor} (ha : A ≤ M.Y) (hb : B ≤ M.Y)
    (he : M.projS A k = M.projS B k) :
    Alike R.D.w (R.psi k A) (R.psi k B) := by
  have hi : Alike R.D.w (R.single k B) (R.single k A) :=
    ⟨R.single_proj hb ha he.ge,R.single_proj ha hb he.le⟩
  exact hi.imp fun t => by rw [psi,psi,he];ring

omit o in
def SameLocal (S : M.FiniteRun Ω) (k : Sensor) : Prop :=
  ∀ A ≤ M.Y, Alike R.D.w (R.psi k A) (S.psi k A)

theorem far_value (S : M.FiniteRun Ω)
    (hw : R.D.w = S.D.w) (hs : R.D.scale = S.D.scale)
    (hi : R.SameLocal S i) (hj : R.SameLocal S j)
    (hp : R.Measured (M.panel q i j l) (h.blank i j l) (R.duo i j) (fun t => x t + y t))
    (hz : R.Measured (M.panel q i j l) (h.hide i j l (coeff q i) (coeff q j)) (R.duo i j) z) :
    Allow R.D.w (fun t => x t + y t - z t) (fun t => R.offset q t + S.waste t) := by
  have hb := M.small_net_le.trans M.N_le
  have hl := (M.side_in_net _ o.rot').trans hb
  have hv := S.net_surplus o
  rw [← hw] at hv
  have H₁ := (R.forms_value o h (M.coeff_ne h i) hp hz).le
  have H₂ := (R.far_pre o h).add (R.blank_lower o h)
  have H₃ := ((hi _ hb).ge.add (hj _ hb).ge).add (hi _ hl).le
  refine (((H₁.add H₂).add H₃).add hv).imp fun t => ?_
  rw [waste,hs]
  linarith


end ThreeSensors.Model.FiniteRun

end
