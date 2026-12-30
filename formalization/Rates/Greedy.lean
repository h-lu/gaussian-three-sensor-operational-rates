module

public import Rates.Bracket

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

/-- Greedy augmentation with no tie-breaking assumption on the prices. -/
structure Capacity {ι : Type} [DecidableEq ι] (f : Finset ι → ℝ) : Prop where
  empty : f ∅ = 0
  mono : ∀ ⦃I J⦄, I ⊆ J → f I ≤ f J
  submod : ∀ I J, f (I ∪ J) + f (I ∩ J) ≤ f I + f J

namespace Capacity
variable {ι : Type} [DecidableEq ι] {f : Finset ι → ℝ}

structure Sat (f : Finset ι → ℝ) (I : Finset ι) (z : ι → ℝ) : Prop where
  nonneg : 0 ≤ z
  bound : ∀ J ⊆ I, ∑ x ∈ J, z x ≤ f J
  tight : ∑ x ∈ I, z x = f I

theorem start (hf : Capacity f) : Sat f ∅ 0 := by
  exact ⟨le_rfl,fun J h => by simp [Finset.subset_empty.mp h,hf.empty],by simp [hf.empty]⟩

theorem step (hf : Capacity f) {I : Finset ι} {z : ι → ℝ} (hs : Sat f I z)
    (i : ι) (hi : i ∉ I) :
    ∃ w : ι → ℝ, Sat f (insert i I) w ∧ ∀ J ⊆ I, ∑ a ∈ J, w a = ∑ a ∈ J, z a := by
  let w := Function.update z i (f (insert i I) - f I)
  have hwi : w i = f (insert i I) - f I := by simp [w]
  have hJ (J : Finset ι) (h : J ⊆ I) : ∑ a ∈ J, w a = ∑ a ∈ J, z a :=
    Finset.sum_congr rfl fun a ha => Function.update_of_ne (show a ≠ i from
      fun he => hi (he ▸ h ha)) _ _
  refine ⟨w,⟨?_,?_,?_⟩,hJ⟩
  · intro x
    by_cases h : x = i
    · subst x
      exact hwi.ge.trans' (sub_nonneg.mpr (hf.mono (Finset.subset_insert _ _)))
    · change 0 ≤ w x
      rw [show w x = z x from Function.update_of_ne h _ _]
      exact hs.nonneg x
  · intro J hj
    by_cases he : i ∈ J
    · have heJ : J.erase i ⊆ I := by
        intro x hx
        exact (Finset.mem_insert.mp (hj (Finset.mem_erase.mp hx).2)).resolve_left
          (Finset.mem_erase.mp hx).1
      have hU : I ∪ J = insert i I := by
        ext x
        simp only [Finset.mem_union,Finset.mem_insert]
        exact ⟨fun h => h.elim Or.inr (fun h => Finset.mem_insert.mp (hj h)),
          fun h => h.elim (fun hx => Or.inr (hx.symm ▸ he)) Or.inl⟩
      have hI : I ∩ J = J.erase i := by
        ext x
        exact ⟨fun h => Finset.mem_erase.mpr ⟨fun hx => hi
          (hx ▸ (Finset.mem_inter.mp h).1),(Finset.mem_inter.mp h).2⟩,
          fun h => Finset.mem_inter.mpr ⟨heJ h,(Finset.mem_erase.mp h).2⟩⟩
      have ht := hf.submod I J
      rw [hU,hI] at ht
      rw [← Finset.add_sum_erase J w he,hJ _ heJ,hwi]
      linarith [hs.bound _ heJ]
    · have h : J ⊆ I := fun x hx => (Finset.mem_insert.mp (hj hx)).resolve_left
        (fun h => he (h ▸ hx))
      rw [hJ _ h]
      exact hs.bound _ h
  · rw [Finset.sum_insert hi,hwi,hJ _ (Finset.Subset.refl _),hs.tight]
    ring

theorem extend (hf : Capacity f) {I J : Finset ι} {z : ι → ℝ} (hs : Sat f I z)
    (h : I ⊆ J) :
    ∃ w : ι → ℝ, Sat f J w ∧ ∀ K ⊆ I, ∑ a ∈ K, w a = ∑ a ∈ K, z a := by
  have aux (R : Finset ι) (hr : Disjoint I R) :
      ∃ w : ι → ℝ, Sat f (I ∪ R) w ∧ ∀ K ⊆ I, ∑ a ∈ K, w a = ∑ a ∈ K, z a := by
    induction R using Finset.induction_on with
    | empty => exact ⟨z,by simpa using hs,fun _ _ => rfl⟩
    | @insert i R hR ih =>
      obtain ⟨w,hw,he⟩ := ih (hr.mono_right (Finset.subset_insert _ _))
      have hi : i ∉ I := fun h => Finset.disjoint_left.mp hr h (Finset.mem_insert_self _ _)
      obtain ⟨v,hv,hv'⟩ := hf.step hw i (by simp [hi,hR])
      rw [Finset.union_insert]
      exact ⟨v,hv,fun K hK => (hv' K (hK.trans Finset.subset_union_left)).trans (he K hK)⟩
  have he : I ∪ (J \ I) = J := Finset.union_sdiff_of_subset h
  rw [← he]
  exact aux _ Finset.disjoint_sdiff

end Capacity

namespace Model

variable (M : Model)

def group (J : Finset Block) : M.Space := ⨆ S ∈ J, M.common S

def capacity (L : Set Dir) (u : ℝ) (J : Finset Block) := M.br L u (M.group J)

theorem group_mono {I J : Finset Block} (h : I ⊆ J) : M.group I ≤ M.group J :=
  iSup₂_le fun b hb => le_iSup₂ (f:=fun a (_ : a ∈ J) => M.common a) b (h hb)

theorem capacity_good (L : Set Dir) (u : ℝ) (hz : M.br L u ⊥ = 0) :
    Capacity (M.capacity L u) := by
  refine ⟨by simpa [capacity,group] using hz,
    fun _ _ h => M.br_mono L u (M.group_mono h),?_⟩
  intro I J
  have hl : M.group (I ∪ J) ≤ M.group I ⊔ M.group J := by
    apply iSup₂_le
    intro b hb
    rcases Finset.mem_union.mp hb with hi|hj
    · exact le_sup_of_le_left (le_iSup₂ (f:=fun a (_ : a ∈ I) => M.common a) b hi)
    · exact le_sup_of_le_right (le_iSup₂ (f:=fun a (_ : a ∈ J) => M.common a) b hj)
  have hi : M.group (I ∩ J) ≤ M.group I ⊓ M.group J :=
    le_inf (M.group_mono Finset.inter_subset_left) (M.group_mono Finset.inter_subset_right)
  exact (add_le_add (M.br_mono L u hl) (M.br_mono L u hi)).trans (M.br_submod L u _ _)

end Model

end ThreeSensors

end
