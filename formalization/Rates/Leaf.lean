module

public import Rates.Polar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.FD.Draw


variable {E : Type} [AddCommGroup E] [Module ℝ E] (X Y Z : Draw E)

def linearForm (a b : ℝ) := (Y.times a).plus (Z.times b)

theorem times_ent {a : ℝ} (ha : a ≠ 0) : (X.times a).ent = X.ent :=
  X.ent_map_of_injective (smul_right_injective _ ha)

theorem form_scale (a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (linearForm Y Z (r*a) (r*b)).ent = (linearForm Y Z a b).ent := by
  rw [← times_ent (linearForm Y Z a b) hr]
  refine ent_congr (Equiv.refl (Y.I × Z.I)) ?_ (fun _ _ => Iff.rfl)
  intro i
  change (r*a) • Y.val i.1 + (r*b) • Z.val i.2 = r • (a • Y.val i.1 + b • Z.val i.2)
  rw [smul_add,mul_smul,mul_smul]

theorem form_large (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Z.ent ≤ (linearForm Y Z a b).ent :=
  (Z.times_ent hb).ge.trans (le_plus' _ _)

theorem leaf_lower (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    X.ent + (linearForm Y Z a b).ent ≤
      ((Y.prod Z).plus (X.map (fun x => (b • x,(-a) • x)))).ent := by
  let T := X.map (fun x => (b • x,(-a) • x))
  let F (p : E × E) := a • p.1 + b • p.2
  have hiz : T.ent = X.ent := X.ent_map_of_injective fun u v h =>
    smul_right_injective E hb (congrArg Prod.fst h)
  have ht : (T.map F).ent = 0 := by
    have he : Setoid.ker (fun i => F (T.val i)) = ⊤ := by
      refine Setoid.ext fun i j => iff_of_true ?_ trivial
      change a • b • X.val i + b • (-a) • X.val i = a • b • X.val j + b • (-a) • X.val j
      module
    exact (congrArg (fun P => h P X.lab) he).trans (top_h _)
  have h := (Y.prod Z).map_gain T F (fun x y => by
    simp [F,smul_add,add_add_add_comm])
  rw [ht,sub_zero,hiz] at h
  have hh := ((Y.prod Z).map F).le_plus (T.map F)
  rw [add_comm]
  exact le_sub_iff_add_le.mp (hh.trans h)

theorem leaf (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    X.ent + (linearForm Y Z a b).ent - Y.ent - Z.ent ≤
      X.increase Y b + X.increase Z (-a) := by
  let B := (Y.prod Z).prod X
  let F (p : (E × E) × E) := p.1.1 + b • p.2
  let G (p : (E × E) × E) := p.1.2 + (-a) • p.2
  have h := (X.leaf_lower Y Z a hb).trans (B.ent_pair_le F G)
  have h₁ : (B.map F).ent = (Y.plus (X.times b)).ent :=
    plus_prod_fst Y Z (X.times b) id
  have h₂ : (B.map G).ent = (Z.plus (X.times (-a))).ent :=
    plus_prod_snd Y Z (X.times (-a)) id
  unfold increase
  linarith

end ThreeSensors.FD.Draw

end
