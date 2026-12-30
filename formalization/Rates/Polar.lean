module

public import Solution.EntropyTriangle
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.FD.Draw


variable {E : Type} [AddCommGroup E] [Module ℝ E] (X Y Z : Draw E)

def times (k : ℝ) := X.map (fun x => k • x)
def increase (k : ℝ) := (Y.plus (X.times k)).ent - Y.ent

def branch := ((X.prod X).given (fun p => p.1+p.2)).map Prod.fst

theorem increase_nonneg (k : ℝ) : 0 ≤ X.increase Y k := sub_nonneg.mpr (Y.le_plus _)

theorem times_one : X.times 1 = X := by simp [times,map]
theorem times_neg : X.times (-1) = X.neg := by simp [times,neg]
theorem ent_zero : (X.times 0).ent = 0 := by
  have he : Setoid.ker (fun i => (0:ℝ) • X.val i) = ⊤ :=
    Setoid.ext fun _ _ => iff_of_true (by simp [Setoid.ker_def]) trivial
  exact (congrArg (fun P => h P X.lab) he).trans (top_h _)

theorem increase_zero : X.increase Y 0 = 0 := by
  have h := Y.plus_le (X.times 0)
  rw [ent_zero,add_zero] at h
  exact sub_eq_zero.mpr (le_antisymm h (Y.le_plus _))

omit [Module ℝ E] in
theorem branch_identity : (X.plus X).ent + X.branch.ent = 2*X.ent := by
  let W := (X.prod X).given (fun p => p.1 + p.2)
  have he : X.branch.ent = W.ent := by
    have he : Setoid.ker (fun i => (W.val i).1) ⊓ W.lab = Setoid.ker W.val ⊓ W.lab := by
      apply Setoid.ext
      intro i j
      constructor
      · rintro ⟨h,hL⟩
        have hv : (W.val i).1 = (W.val j).1 := h
        have ht : (W.val i).1+(W.val i).2 = (W.val j).1+(W.val j).2 := hL.1
        rw [hv] at ht
        exact ⟨Prod.ext hv (add_left_cancel ht),hL⟩
      · exact fun h => ⟨congrArg Prod.fst h.1,h.2⟩
    change h (Setoid.ker (fun i => (W.val i).1)) W.lab = _
    rw [h,he]
    rfl
  rw [he]
  unfold W
  rw [ent_given,ent_prod]
  unfold plus
  ring

theorem joint_increase (k : ℝ) :
    (X.plus X).increase Y k ≤ 2*X.increase Y k := by
  have e : (X.plus X).times k = (X.times k).plus (X.times k) := by
    simp [times,plus,prod,map,smul_add]
  unfold increase
  rw [e]
  have h := (X.times k).diminish Y (X.times k)
  rw [plus_assoc,plus_comm (X.times k) (Y.plus _),plus_assoc,plus_comm (X.times k) Y] at h
  linarith

theorem sum_increase (a b : ℝ) :
    (Y.plus ((X.times a).plus (X.times b))).ent - Y.ent ≤
      X.increase Y a + X.increase Y b := by
  have h := (X.times b).diminish Y (X.times a)
  rw [plus_assoc,plus_comm (X.times b) (Y.plus _),plus_assoc,plus_comm (X.times b) Y] at h
  unfold increase
  linarith

theorem branch_increase (a b : ℝ) :
    X.branch.increase Y (a-b) ≤ X.increase Y a + X.increase Y b := by
  apply le_trans _ (X.sum_increase Y a b)
  refine sub_le_sub ?_ le_rfl
  let V := Y.I × X.I × X.I
  let S (w : V) := X.val w.2.1 + X.val w.2.2
  let P := Setoid.ker (fun w : V => Y.val w.1 + (a-b) • X.val w.2.1)
  let Q := Setoid.ker (fun w : V => Y.val w.1 + (a • X.val w.2.1 + b • X.val w.2.2))
  let L := Y.lab.prod X.branch.lab
  have hd (w : V) : Y.val w.1 + (a-b) • X.val w.2.1 + b • S w =
      Y.val w.1 + (a • X.val w.2.1 + b • X.val w.2.2) := by unfold S;module
  have he : P ⊓ L = Q ⊓ L := by
    refine Setoid.ext fun i j => and_congr_left fun hL => ?_
    have hs : S i = S j := hL.2.1
    simp only [P,Q,Setoid.ker_def,← hd,hs,add_left_inj]
  change h P L ≤ h Q (Y.lab.prod (X.lab.prod X.lab))
  have hL : L ≤ Y.lab.prod (X.lab.prod X.lab) := fun _ _ h => ⟨h.1,h.2.2⟩
  refine le_trans ?_ (h_mono Q hL)
  unfold h
  rw [he]


end ThreeSensors.FD.Draw

end
