module

public import Rates.TestScale

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {I : Type} [Fintype I] [Nonempty I]

theorem entropy_bound {Y : Type} {f : I → Y} {S : Finset Y} (hs : ∀ i, f i ∈ S) :
    H (Setoid.ker f) ≤ log S.card := by
  rw [← h_top]
  apply h_list
  intro i T _ hd
  have hn := (Finset.card_pos.mpr (show S.Nonempty from ⟨_,hs (Classical.arbitrary I)⟩))
  rw [exp_log (by positivity)]
  exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn f (fun j _ => hs j)
    (fun j hj k hk e => hd _ hj _ hk e))

abbrev Side (I : Type) := Fin 5 → Setoid I

structure Pattern (A B : Side I) (s t r w : ℝ) : Prop where
  left : ∀ i, H (A i) ≤ s
  right : ∀ i, H (B i) ≤ t
  diag : ∀ i, s+t-w ≤ H (A i ⊓ B i)
  cross : ∀ i j, i < j → H (A i ⊓ B j) ≤ s+t-r

namespace Pattern
variable {A B : Side I} {s t r w : ℝ} (P : Pattern A B s t r w)

@[instance_reducible] def rev (A : Side I) : Side I := fun i => A i.rev
include P

omit [Nonempty I] in
theorem swap : Pattern (rev B) (rev A) t s r w := by
  refine ⟨fun _ => P.right _,fun _ => P.left _,fun i => ?_,fun i j hij => ?_⟩
  · rw [add_comm t,inf_comm]
    exact P.diag _
  rw [add_comm t,inf_comm]
  exact P.cross _ _ (Fin.rev_lt_rev.mpr hij)

theorem both {i j : Fin 5} (hij : i < j) :
    h (A i) (B j) ≤ s-r+w ∧ h (B j) (A i) ≤ t-r+w := by
  have ha := P.diag i
  have hb := P.diag j
  have h₀ := P.cross i j hij
  rw [h,h,inf_comm (B j) (A i)]
  constructor
  · linarith only [hb,h₀,H_subadd (A j) (B j),P.left j]
  linarith only [ha,h₀,H_subadd (A i) (B i),P.right i]

theorem triple {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    h (B k) (A i ⊓ A j) ≤ s+t-3*r+4*w ∧
    H (A i ⊓ A j) ≤ s+r+(s+t-3*r+4*w) := by
  let L := A i ⊓ A j
  have hu : H (B k ⊓ L) ≤ t+2*(s-r+w) := by
    have he := h_subadd (A i) (A j) (B k)
    change h L (B k) ≤ _ at he
    rw [h,inf_comm] at he
    linarith only [he,P.right k,(P.both hjk).1,(P.both (hij.trans hjk)).1]
  have hl : s+r-2*w ≤ H L := by
    have hh := h_mono (B j) (show L ≤ A i from inf_le_left)
    have hh' : H (A j ⊓ B j) ≤ H (B j ⊓ L) :=
      H_anti (le_inf (inf_le_right.trans inf_le_right) inf_le_left)
    rw [h] at hh
    linarith only [hh,hh',P.diag j,(P.both hij).2]
  refine ⟨?_,?_⟩
  · change H (B k ⊓ L) - H L ≤ _
    linarith only [hu,hl]
  have hh : H L ≤ H (B k ⊓ L) := H_anti inf_le_right
  change H L ≤ _
  have hw : 0 ≤ w := by linarith only [P.diag j,H_subadd (A j) (B j),P.left j,P.right j]
  linarith only [hh,hu,hw]

theorem half : s+t-w ≤ s+r+5*(s+t-3*r+4*w) := by
  let L := A 0 ⊓ A 1
  have h₁ := P.triple (i:=0) (j:=1) (k:=2) (by decide) (by decide)
  have h₂ := (P.triple (i:=0) (j:=1) (k:=3) (by decide) (by decide)).1
  have h₃ := (P.triple (i:=0) (j:=1) (k:=4) (by decide) (by decide)).1
  have h₄ : h (A 2) (B 4 ⊓ B 3) ≤ t+s-3*r+4*w :=
    (P.swap.triple (i:=0) (j:=1) (k:=2) (by decide) (by decide)).1
  have h₅ := h_triangle (A 2) (B 4 ⊓ B 3) L
  have h₆ := h_mono (A 2) (show (B 4 ⊓ B 3) ⊓ L ≤ B 4 ⊓ B 3 from inf_le_left)
  have h₇ : H (A 2 ⊓ B 2) ≤ h (A 2 ⊓ B 2) L + H L := by
    rw [h,sub_add_cancel]
    exact H_anti inf_le_left
  change h (B 2) L ≤ _ ∧ H L ≤ _ at h₁
  change h (B 3) L ≤ _ at h₂
  change h (B 4) L ≤ _ at h₃
  linarith only [P.diag 2,h₁.1,h₁.2,h₂,h₃,h₄,h₅,h₆,h₇,h_subadd (A 2) (B 2) L,
    h_subadd (B 4) (B 3) L]

theorem five : 28*r ≤ 9*(s+t) + 42*w := by
  linarith only [P.half,P.swap.half]
end Pattern

end ThreeSensors.Cross

end
