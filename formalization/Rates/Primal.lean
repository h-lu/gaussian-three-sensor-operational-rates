module

public import Rates.SplitRank

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Observations

variable (O : Observations)

/-- Directions invisible to a reading. -/
def R (i : Sensor) : Submodule ℝ O.X := (O.reading i).ker

theorem joint_injective {x : O.X} (h0 : x ∈ O.R 0) (h1 : x ∈ O.R 1) (h2 : x ∈ O.R 2) :
    x = 0 := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem row_ann {k : ℕ} (F : O.X →ₗ[ℝ] Vec k) : O.row F = F.ker.dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker _

theorem forms_ann (i : Sensor) : O.forms i = (O.R i).dualAnnihilator := O.row_ann _

theorem rho_sum : ∑ i, O.ρ i =
    finrank ℝ ↥(O.R 0 ⊓ O.R 1) + finrank ℝ ↥(O.R 0 ⊓ O.R 2) +
      finrank ℝ ↥(O.R 1 ⊓ O.R 2) := by
  have e (i j l : Sensor) (hj : j ≠ i) (hl : l ≠ i) (he : ∀ t, t ≠ i → t = j ∨ t = l) :
      O.ρ i = finrank ℝ ↥(O.R j ⊓ O.R l) := by
    have aux : (⨆ t ≠ i, O.forms t) = O.forms j ⊔ O.forms l := by
      refine le_antisymm (iSup₂_le fun t ht => ?_)
        (sup_le (le_iSup₂_of_le j hj le_rfl) (le_iSup₂_of_le l hl le_rfl))
      rcases he t ht with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    rw [ρ, aux, forms_ann, forms_ann, ← Subspace.dualAnnihilator_inf_eq, n]
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (O.R j ⊓ O.R l)
    omega
  rw [Fin.sum_univ_three, e 0 1 2 (by decide) (by decide) (by decide),
    e 1 0 2 (by decide) (by decide) (by decide), e 2 0 1 (by decide) (by decide) (by decide)]
  omega

/-- Annihilator of the span of the repeated forms. -/
def L : Submodule ℝ O.X :=
  (O.R 0 ⊔ O.R 1) ⊓ (O.R 0 ⊔ O.R 2) ⊓ (O.R 1 ⊔ O.R 2)

theorem repeated_ann : O.repeated = O.L.dualAnnihilator := by
  simp only [repeated, forms_ann, L, Subspace.dualAnnihilator_inf_eq,
    Submodule.dualAnnihilator_sup_eq]

theorem L_dim : finrank ℝ O.L + finrank ℝ O.repeated = O.n := by
  rw [O.repeated_ann]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

/-- The space of lifts, before application of a target map. -/
def lifts : Submodule ℝ (O.X × O.X) :=
  ((O.R 1).prod (O.R 0)) ⊓ (O.R 2).comap (LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _)

theorem mem_lifts (x y : O.X) :
    (x,y) ∈ O.lifts ↔ (x ∈ O.R 1 ∧ y ∈ O.R 0) ∧ x-y ∈ O.R 2 := Iff.rfl

theorem K_image {k : ℕ} (F : O.X →ₗ[ℝ] Vec k) :
    (O.model F).K 1 = O.lifts.map (F.prodMap F) := by
  apply SetLike.ext
  intro z
  change Vec k × Vec k at z
  obtain ⟨u,v⟩ := z
  refine ((O.model F).mem_K 1 u v).trans ?_
  change (∃ x y : O.X, O.reading 1 x = 0 ∧ O.reading 0 y = 0 ∧
    O.reading 2 x = O.reading 2 y ∧ F x = u ∧ F y = v) ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,hxy,rfl,rfl⟩
    refine ⟨(x,y), ⟨⟨hx,hy⟩, ?_⟩, rfl⟩
    change O.reading 2 (x-y) = 0
    rw [map_sub,hxy,sub_self]
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hxy⟩,e⟩
    change O.reading 2 (x-y) = 0 at hxy
    rw [map_sub,sub_eq_zero] at hxy
    exact ⟨x,y,hx,hy,hxy,congrArg Prod.fst e,congrArg Prod.snd e⟩

def leftL : Submodule ℝ O.X := O.lifts.map (LinearMap.fst ℝ _ _)
def rightL : Submodule ℝ O.X := O.lifts.map (LinearMap.snd ℝ _ _)

theorem leftL_eq : O.leftL = O.R 1 ⊓ (O.R 0 ⊔ O.R 2) := by
  ext x
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hw⟩,rfl⟩
    exact ⟨hu,Submodule.mem_sup.mpr ⟨v,hv,u-v,hw,add_sub_cancel _ _⟩⟩
  · rintro ⟨hx,h⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨(y+z,y),⟨⟨hx,hy⟩,show y+z-y ∈ O.R 2 by simpa using hz⟩,rfl⟩

theorem rightL_eq : O.rightL = O.R 0 ⊓ (O.R 1 ⊔ O.R 2) := by
  ext y
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hw⟩,rfl⟩
    exact ⟨hv,Submodule.mem_sup.mpr ⟨u,hu,-(u-v),(O.R 2).neg_mem hw,by
      change u + -(u-v) = v
      abel⟩⟩
  · rintro ⟨hy,h⟩
    obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨(x,x+z),⟨⟨hx,hy⟩,show x-(x+z) ∈ O.R 2 by simpa using (O.R 2).neg_mem hz⟩,rfl⟩

theorem L_eq_sup : O.L = O.leftL ⊔ O.rightL := by
  rw [O.leftL_eq, O.rightL_eq]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro x ⟨⟨h1,h2⟩,h3⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h1
    refine Submodule.mem_sup.mpr ⟨b,⟨hb,?_⟩,a,⟨ha,?_⟩,add_comm _ _⟩
    · simpa using (O.R 0 ⊔ O.R 2).sub_mem h2 (Submodule.mem_sup_left ha)
    · simpa using (O.R 1 ⊔ O.R 2).sub_mem h3 (Submodule.mem_sup_left hb)
  · exact le_inf (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
      (inf_le_left.trans le_sup_left)
  · exact le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left))
      inf_le_right

theorem left_inf_right : O.leftL ⊓ O.rightL = O.R 0 ⊓ O.R 1 := by
  rw [O.leftL_eq, O.rightL_eq]
  exact le_antisymm (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left))
    (le_inf (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_left)))

end ThreeSensors.Observations

end
