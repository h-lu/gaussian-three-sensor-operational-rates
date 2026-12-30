module

public import Rates.Greedy

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

namespace Prefix
open Block

def first : Finset Block := {Block.all}
def second (i j : Sensor) : Finset Block := insert (pair i j) first
def third (i j l : Sensor) : Finset Block := insert (pair i l) (second i j)
def fourth (i j l : Sensor) (heavy : Bool) : Finset Block :=
  insert (if heavy then single i else pair j l) (third i j l)
def fifth (i j l : Sensor) : Finset Block := insert (single i) (fourth i j l false)
def sixth (i j l : Sensor) : Finset Block := insert (single j) (fifth i j l)

variable {i j l : Sensor} (o : Order3 i j l)

theorem nested (i j l : Sensor) (b : Bool) : fourth i j l b ⊆ fifth i j l := by
  cases b
  · exact Finset.subset_insert _ _
  · exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)

theorem greedy (i j l : Sensor) (b : Bool) {f : Finset Block → ℝ} (hf : Capacity f) :
    ∃ z, Capacity.Sat f Finset.univ z ∧
      ∑ a ∈ first, z a = f first ∧
      ∑ a ∈ second i j, z a = f (second i j) ∧
      ∑ a ∈ third i j l, z a = f (third i j l) ∧
      ∑ a ∈ fourth i j l b, z a = f (fourth i j l b) ∧
      ∑ a ∈ fifth i j l, z a = f (fifth i j l) ∧
      ∑ a ∈ sixth i j l, z a = f (sixth i j l) := by
  have h12 : first ⊆ second i j := Finset.subset_insert _ _
  have h23 : second i j ⊆ third i j l := Finset.subset_insert _ _
  have h34 : third i j l ⊆ fourth i j l b := Finset.subset_insert _ _
  have h45 := nested i j l b
  have h56 : fifth i j l ⊆ sixth i j l := Finset.subset_insert _ _
  obtain ⟨z₁,g₁,_⟩ := hf.extend hf.start (Finset.empty_subset first)
  obtain ⟨z₂,g₂,e₂⟩ := hf.extend g₁ h12
  obtain ⟨z₃,g₃,e₃⟩ := hf.extend g₂ h23
  obtain ⟨z₄,g₄,e₄⟩ := hf.extend g₃ h34
  obtain ⟨z₅,g₅,e₅⟩ := hf.extend g₄ h45
  obtain ⟨z₆,g₆,e₆⟩ := hf.extend g₅ h56
  obtain ⟨z,g,e⟩ := hf.extend g₆ (Finset.subset_univ _)
  refine ⟨z,g,?_,?_,?_,?_,?_,?_⟩
  · have h13 := h12.trans h23
    have h14 := h13.trans h34
    have h15 := h14.trans h45
    rw [e _ (h15.trans h56),e₆ _ h15,e₅ _ h14,e₄ _ h13,e₃ _ h12,e₂ _ (Finset.Subset.refl _),g₁.tight]
  · have h24 := h23.trans h34
    have h25 := h24.trans h45
    rw [e _ (h25.trans h56),e₆ _ h25,e₅ _ h24,e₄ _ h23,e₃ _ (Finset.Subset.refl _),g₂.tight]
  · have h35 := h34.trans h45
    rw [e _ (h35.trans h56),e₆ _ h35,e₅ _ h34,e₄ _ (Finset.Subset.refl _),g₃.tight]
  · rw [e _ (h45.trans h56),e₆ _ h45,e₅ _ (Finset.Subset.refl _),g₄.tight]
  · rw [e _ h56,e₆ _ (Finset.Subset.refl _),g₅.tight]
  · rw [e _ (Finset.Subset.refl _),g₆.tight]

def flag (S : Finset Block) (b : Block) : ℕ := if b ∈ S then 1 else 0
def hit (i : Sensor) (b : Block) : ℕ := if i ∈ b.val then 1 else 0

include o in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem identities (b : Block) :
    hit i b = flag (fourth i j l true) b ∧
    hit i b + hit j b = flag (second i j) b + flag (sixth i j l) b ∧
    hit i b + hit j b + hit l b + hit i b =
      1 + flag (fifth i j l) b + flag (third i j l) b + flag first b ∧
    hit i b + hit j b + hit l b = 1 + flag (fourth i j l false) b + flag first b := by
  obtain ⟨h,h',h''⟩ := o
  revert i j l b
  decide

theorem sum_flag (S : Finset Block) (z : Block → ℝ) :
    ∑ b, (flag S b : ℝ) * z b = ∑ b ∈ S, z b := by
  simp [flag,ite_mul]

theorem sum_hit (i : Sensor) (z : Block → ℝ) :
    ∑ b, (hit i b : ℝ) * z b = incident z i := by
  simp [hit,ite_mul,incident]

include o in
theorem totals (z : Block → ℝ) :
    incident z i = ∑ b ∈ fourth i j l true, z b ∧
    incident z i + incident z j = (∑ b ∈ second i j, z b) + ∑ b ∈ sixth i j l, z b ∧
    incident z i + incident z j + incident z l + incident z i =
      (∑ b, z b) + (∑ b ∈ fifth i j l, z b) + (∑ b ∈ third i j l, z b) + ∑ b ∈ first, z b ∧
    incident z i + incident z j + incident z l =
      (∑ b, z b) + (∑ b ∈ fourth i j l false, z b) + ∑ b ∈ first, z b := by
  have lift (a b : Block → ℕ) (h : ∀ x, a x = b x) :
      ∑ x, (a x : ℝ) * z x = ∑ x, (b x : ℝ) * z x := by simp_rw [h]
  have h₁ := lift _ _ (fun x => (identities o x).1)
  have h₂ := lift (fun b => hit i b + hit j b)
    (fun b => flag (second i j) b + flag (sixth i j l) b) (fun x => (identities o x).2.1)
  have h₃ := lift (fun b => hit i b + hit j b + hit l b + hit i b)
    (fun b => 1 + flag (fifth i j l) b + flag (third i j l) b + flag first b)
    (fun x => (identities o x).2.2.1)
  have h₄ := lift (fun b => hit i b + hit j b + hit l b)
    (fun b => 1 + flag (fourth i j l false) b + flag first b) (fun x => (identities o x).2.2.2)
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Finset.sum_add_distrib,
    sum_hit,sum_flag] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩
end Prefix

end ThreeSensors

end
