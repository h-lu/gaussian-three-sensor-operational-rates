module

public import Rates.Primal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Observations

variable (O : Observations)

theorem leftL_dim :
    finrank ℝ O.leftL + finrank ℝ ↥(O.R 0 ⊓ O.R 2) = finrank ℝ O.lifts := by
  let f := LinearMap.fst ℝ O.X O.X
  have he : finrank ℝ ↥(O.lifts ⊓ f.ker) = finrank ℝ ↥(O.R 0 ⊓ O.R 2) := by
    apply le_antisymm
    · apply dim_congr (LinearMap.snd ℝ _ _)
      · rintro ⟨x,y⟩ ⟨⟨⟨_,hy⟩,hz⟩,he⟩
        change x = 0 at he
        subst x
        change 0 - y ∈ O.R 2 at hz
        exact ⟨hy,show y ∈ O.R 2 by simpa using hz⟩
      · exact fun p hp h => Prod.ext hp.2 h
    · apply dim_congr (LinearMap.inr ℝ _ _)
      · rintro y ⟨hy,hz⟩
        exact ⟨⟨⟨(O.R 1).zero_mem,hy⟩,show 0 - y ∈ O.R 2 by simpa using hz⟩,rfl⟩
      · exact fun y _ h => congrArg Prod.snd h
  rw [← he]
  exact dim_map_ker O.lifts f

theorem rightL_dim :
    finrank ℝ O.rightL + finrank ℝ ↥(O.R 1 ⊓ O.R 2) = finrank ℝ O.lifts := by
  let f := LinearMap.snd ℝ O.X O.X
  have he : finrank ℝ ↥(O.lifts ⊓ f.ker) = finrank ℝ ↥(O.R 1 ⊓ O.R 2) := by
    apply le_antisymm
    · apply dim_congr (LinearMap.fst ℝ _ _)
      · rintro ⟨x,y⟩ ⟨⟨⟨hx,_⟩,hz⟩,he⟩
        change y = 0 at he
        subst y
        change x - 0 ∈ O.R 2 at hz
        exact ⟨hx,show x ∈ O.R 2 by simpa using hz⟩
      · exact fun p hp h => Prod.ext h hp.2
    · apply dim_congr (LinearMap.inl ℝ _ _)
      · rintro x ⟨hx,hz⟩
        exact ⟨⟨⟨hx,(O.R 0).zero_mem⟩,show x - 0 ∈ O.R 2 by simpa using hz⟩,rfl⟩
      · exact fun x _ h => congrArg Prod.fst h
  rw [← he]
  exact dim_map_ker O.lifts f

theorem lifts_dim :
    2 * finrank ℝ O.lifts = finrank ℝ O.L + ∑ i, O.ρ i := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq O.leftL O.rightL
  rw [O.left_inf_right, ← O.L_eq_sup] at h
  rw [O.rho_sum]
  have := O.leftL_dim
  have := O.rightL_dim
  omega

/-- The linear combination of the two lifts that a slope-q target kills. -/
def delta (q : ℝ) : (O.X × O.X) →ₗ[ℝ] O.X :=
  LinearMap.snd ℝ _ _ - q • LinearMap.fst ℝ _ _

@[simp] theorem delta_apply (q : ℝ) (p : O.X × O.X) :
    O.delta q p = p.2 - q • p.1 := rfl

/-- The annihilator of the special scalar forms at slope q. -/
def Dq (q : ℝ) : Submodule ℝ O.X := O.lifts.map (O.delta q)

def Gq (q : ℝ) : Submodule ℝ (Dual ℝ O.X) := (O.Dq q).dualAnnihilator

theorem delta_inj {q : ℝ} (h0 : q ≠ 0) (h1 : q ≠ 1) (p : O.X × O.X)
    (hp : p ∈ O.lifts) (hz : O.delta q p = 0) : p = 0 := by
  obtain ⟨x,y⟩ := p
  change y - q • x = 0 at hz
  obtain rfl := sub_eq_zero.mp hz
  rw [mem_lifts] at hp
  have hx0 := ((O.R 0).smul_mem_iff h0).mp hp.1.2
  have hx2 : x ∈ O.R 2 := by
    apply ((O.R 2).smul_mem_iff (sub_ne_zero.mpr h1.symm)).mp
    rw [sub_smul,one_smul]
    exact hp.2
  rw [O.joint_injective hx0 hp.1.1 hx2, smul_zero]
  rfl

theorem Dq_dim {q : ℝ} (h0 : q ≠ 0) (h1 : q ≠ 1) :
    finrank ℝ (O.Dq q) = finrank ℝ O.lifts :=
  dim_map_eq _ _ (O.delta_inj h0 h1)

theorem Dq_le_L (q : ℝ) : O.Dq q ≤ O.L := by
  rw [O.L_eq_sup]
  rintro z ⟨p,hp,rfl⟩
  exact (O.leftL ⊔ O.rightL).sub_mem (Submodule.mem_sup_right ⟨p,hp,rfl⟩)
    (Submodule.mem_sup_left (O.leftL.smul_mem q ⟨p,hp,rfl⟩))

theorem left_sup_Dq (q : ℝ) : O.leftL ⊔ O.Dq q = O.L := by
  have hl : O.leftL ≤ O.L := O.L_eq_sup.symm ▸ le_sup_left
  refine le_antisymm (sup_le hl (O.Dq_le_L q)) ?_
  rw [O.L_eq_sup]
  apply sup_le le_sup_left
  rintro z ⟨p,hp,rfl⟩
  exact Submodule.mem_sup.mpr ⟨q • p.1, O.leftL.smul_mem q ⟨p,hp,rfl⟩,
    p.2 - q • p.1, ⟨p,hp,rfl⟩, add_sub_cancel _ _⟩

theorem cycles_dim : O.cycles + finrank ℝ O.lifts = finrank ℝ O.L := by
  have hd := O.Dq_dim (q:=-1) (by norm_num) (by norm_num)
  have hl := Submodule.finrank_mono (O.Dq_le_L (-1))
  have := O.lifts_dim
  have := O.L_dim
  unfold cycles
  omega

theorem Gq_dim {q : ℝ} (h0 : q ≠ 0) (h1 : q ≠ 1) : finrank ℝ (O.Gq q) = O.g := by
  have he : finrank ℝ (O.Dq q) + finrank ℝ (O.Gq q) = O.n :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq _
  have := O.Dq_dim h0 h1
  have := O.cycles_dim
  have := O.L_dim
  unfold g
  omega

theorem cycles_quot {q : ℝ} (h0 : q ≠ 0) (h1 : q ≠ 1) :
    finrank ℝ (O.leftL.map (O.Dq q).mkQ) = O.cycles := by
  have he := dim_quot_map_sup O.leftL (O.Dq q)
  rw [O.left_sup_Dq, O.Dq_dim h0 h1] at he
  have := O.cycles_dim
  omega

end ThreeSensors.Observations

end
