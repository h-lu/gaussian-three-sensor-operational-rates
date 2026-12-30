module

public import Rates.LineTests

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

/-- The zero space, a line in L, and the whole coefficient plane.
The second argument is the unprojected image, the third its charge in units of u. -/
inductive Test (L : Set Dir) : M.Space → ℝ → Prop
  | zero : Test L ⊥ 0
  | line (ξ : Dir) (hξ : ξ ∈ L) : Test L (M.E ξ) 1
  | plane : Test L M.Nplus 2

variable {M} {L : Set Dir} {Z W : M.Space} {r s : ℝ}

theorem Test.le (h : M.Test L Z r) : Z ≤ M.Nplus := by
  cases h with
  | zero => exact bot_le
  | line => exact M.E_le _
  | plane => exact le_rfl

theorem Test.combine (h : M.Test L Z r) (g : M.Test L W s) :
    ∃ (a b : ℝ) (Y : M.Space), M.Test L (Z ⊔ W) a ∧ M.Test L Y b ∧
      Y ≤ Z ⊓ W ∧ a+b = r+s := by
  cases h with
  | zero => exact ⟨s,0,⊥,by simpa using g,.zero,bot_le,by ring⟩
  | plane =>
    rw [sup_eq_left.mpr g.le]
    exact ⟨2,s,W,.plane,g,le_inf g.le le_rfl,rfl⟩
  | line x hx =>
    cases g with
    | zero => exact ⟨1,0,⊥,by rw [sup_bot_eq];exact .line x hx,.zero,bot_le,rfl⟩
    | plane =>
      rw [sup_eq_right.mpr (M.E_le x)]
      exact ⟨2,1,_,.plane,.line x hx,le_inf le_rfl (M.E_le x),by norm_num⟩
    | line y hy =>
      by_cases h : x = y
      · subst y
        rw [sup_idem,inf_idem]
        exact ⟨1,1,_,.line x hx,.line x hx,le_rfl,rfl⟩
      · rw [M.E_sup h]
        exact ⟨2,0,_,.plane,.zero,bot_le,by norm_num⟩

variable (M L)

/-- Constraint for all pencil tests on one prefix space. -/
def ValidBracket (u : ℝ) (A : M.Space) (v : ℝ) :=
  ∀ Z r, M.Test L Z r → v ≤ M.rd (A ⊔ Z) - r*u

theorem bracket_exists (u : ℝ) (A : M.Space) :
    ∃ v : ℝ, M.ValidBracket L u A v ∧
      ∃ Z r, M.Test L Z r ∧ v = M.rd (A ⊔ Z) - r*u := by
  let c := min (M.rd A) (M.rd (A ⊔ M.Nplus)-2*u)
  have hc : ∃ Z r, M.Test L Z r ∧ c = M.rd (A ⊔ Z) - r*u := by
    rcases min_choice (M.rd A) (M.rd (A ⊔ M.Nplus)-2*u) with he|he
    · exact ⟨_,_,.zero,by simp [c,he]⟩
    · exact ⟨_,_,.plane,he⟩
  by_cases hl : ∀ ξ ∈ L, c ≤ M.rd (A ⊔ M.E ξ)-u
  · refine ⟨c,?_,hc⟩
    intro Z r h
    cases h with
    | zero => simp [c]
    | plane => exact min_le_right _ _
    | line ξ hξ => simpa using hl ξ hξ
  push Not at hl
  obtain ⟨ξ,hξ,hle⟩ := hl
  let S := {n : ℕ | ∃ a ∈ L, finrank ℝ ((A ⊔ M.E a).map M.D) = n}
  obtain ⟨a,ha,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,ξ,hξ,rfl⟩)
  have hm (b) (hb : b ∈ L) : M.rd (A ⊔ M.E a) ≤ M.rd (A ⊔ M.E b) := by
    apply Nat.cast_le.mpr
    rw [he]
    exact Nat.sInf_le (s:=S) ⟨b,hb,rfl⟩
  have ht : M.rd (A ⊔ M.E a) - u ≤ c := by linarith [hm ξ hξ]
  refine ⟨M.rd (A ⊔ M.E a)-u,?_,_,_,.line a ha,by ring⟩
  intro Z r h
  cases h with
  | zero => simpa using ht.trans (min_le_left _ _)
  | plane => exact ht.trans (min_le_right _ _)
  | line b hb => rw [one_mul]; exact sub_le_sub (hm _ hb) le_rfl

def br (u : ℝ) (A : M.Space) : ℝ := (M.bracket_exists L u A).choose

variable {M L} {A B : M.Space} {u v : ℝ}

theorem br_spec (M : Model) (L : Set Dir) (u : ℝ) (A : M.Space) :
    M.ValidBracket L u A (M.br L u A) := (M.bracket_exists L u A).choose_spec.1

theorem br_witness (M : Model) (L : Set Dir) (u : ℝ) (A : M.Space) :
    ∃ Z r, M.Test L Z r ∧ M.br L u A = M.rd (A ⊔ Z) - r*u :=
  (M.bracket_exists L u A).choose_spec.2

theorem le_br : v ≤ M.br L u A ↔ M.ValidBracket L u A v := by
  refine ⟨fun h Z r hz => h.trans (M.br_spec L u A Z r hz),fun h => ?_⟩
  obtain ⟨Z,r,hz,he⟩ := M.br_witness L u A
  exact (h Z r hz).trans_eq he.symm

theorem le_br_iff : v ≤ M.br L u A ↔
    v ≤ M.rd A ∧ (∀ ξ ∈ L, v + u ≤ M.rd (A ⊔ M.E ξ)) ∧
      v + 2*u ≤ M.rd (A ⊔ M.Nplus) := by
  rw [le_br]
  constructor
  · intro h
    refine ⟨by simpa using h _ _ .zero, fun ξ hξ => ?_, le_sub_iff_add_le.mp (h _ _ .plane)⟩
    simpa using le_sub_iff_add_le.mp (h _ _ (.line ξ hξ))
  · rintro ⟨ha,hl,hp⟩ Z r ht
    cases ht with
    | zero => simpa using ha
    | line ξ hξ => simpa using le_sub_iff_add_le.mpr (hl ξ hξ)
    | plane => exact le_sub_iff_add_le.mpr hp

theorem br_zero (M : Model) (L : Set Dir) (u : ℝ) (A : M.Space) :
    M.br L u A ≤ M.rd A := (le_br_iff.mp le_rfl).1

theorem br_line (M : Model) {L : Set Dir} (u : ℝ) (A : M.Space) (ξ : Dir) (h : ξ ∈ L) :
    M.br L u A + u ≤ M.rd (A ⊔ M.E ξ) := (le_br_iff.mp le_rfl).2.1 ξ h

theorem br_plane (M : Model) (L : Set Dir) (u : ℝ) (A : M.Space) :
    M.br L u A + 2*u ≤ M.rd (A ⊔ M.Nplus) := (le_br_iff.mp le_rfl).2.2

theorem br_mono (M : Model) (L : Set Dir) (u : ℝ) {A B : M.Space} (h : A ≤ B) :
    M.br L u A ≤ M.br L u B := by
  rw [le_br]
  intro Z r hz
  exact (M.br_spec L u A Z r hz).trans (sub_le_sub (M.rd_mono (sup_le_sup_right h _)) le_rfl)

theorem br_submod (M : Model) (L : Set Dir) (u : ℝ) (A B : M.Space) :
    M.br L u (A ⊔ B) + M.br L u (A ⊓ B) ≤ M.br L u A + M.br L u B := by
  obtain ⟨Z,r,hz,he⟩ := M.br_witness L u A
  obtain ⟨W,s,hw,hf⟩ := M.br_witness L u B
  obtain ⟨a,b,Y,h₁,h₂,hy,h₃⟩ := hz.combine hw
  have ha := M.br_spec L u (A ⊔ B) _ _ h₁
  rw [sup_sup_sup_comm] at ha
  have hb := M.br_spec L u (A ⊓ B) _ _ h₂
  have hl : (A ⊓ B) ⊔ Y ≤ (A ⊔ Z) ⊓ (B ⊔ W) :=
    le_inf (sup_le_sup inf_le_left (hy.trans inf_le_left))
      (sup_le_sup inf_le_right (hy.trans inf_le_right))
  linarith only [ha,hb,M.rd_mono hl,M.rd_submod (A ⊔ Z) (B ⊔ W),
    congrArg (fun t => t*u) h₃,he,hf]

end ThreeSensors.Model

end
