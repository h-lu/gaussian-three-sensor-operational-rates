module

public import Rates.GraphSpaces

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

/-- Target preimage under the graph embedding. -/
def pull (A : M.Space) := A.comap M.B

theorem pull_inf (A B : M.Space) :
    M.pull (A ⊓ B) = M.pull A ⊓ M.pull B := Submodule.comap_inf _ _ _

theorem dimR_pull (A : M.Space) : dimR (M.pull A) = dimR A - M.rd A := by
  rw [M.rd_eq, ← dimR_map_inj M.injective_B (M.pull A),pull,
    Submodule.map_comap_eq,T,sub_sub_cancel]

theorem S_pull (I : Finset Sensor) : M.S I = M.pull (M.spaceSum I) := by
  have he := congrArg (Submodule.comap M.B) (M.map_B_cut I)
  rw [Submodule.comap_map_eq_of_injective M.injective_B,Submodule.comap_inf,
    show M.B.range.comap M.B = ⊤ from top_unique fun x _ => ⟨x,rfl⟩,top_inf_eq] at he
  exact he

theorem S_one (i : Sensor) : M.S {i} = M.pull (M.U i) := by
  rw [M.S_pull]
  simp [spaceSum]

theorem spaceSum_pair (i j : Sensor) :
    M.spaceSum {i,j} = M.U i ⊔ M.U j := by simp only [spaceSum, Finset.iSup_insert, Finset.iSup_singleton]

theorem S_two (i j : Sensor) : M.S {i,j} = M.pull (M.U i ⊔ M.U j) := by
  rw [M.S_pull,M.spaceSum_pair]

theorem C_pull : M.C = M.pull M.Nplus := by
  rw [C,M.S_two,M.S_two,M.S_two,← M.pull_inf,← M.pull_inf]
  rfl

theorem P₀_pull : M.P₀ = M.pull M.C₀ := by
  rw [P₀, M.S_one, M.S_one, M.S_one,← M.pull_inf,← M.pull_inf]
  rfl

theorem sumU_top (h : Function.Surjective M.F) {i j l : Sensor} (o : Order3 i j l) :
    M.U i ⊔ M.U j ⊔ M.U l = ⊤ := by
  have hs : M.spaceSum Finset.univ = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,rfl⟩ := M.surjective_A_of_surjective h z
    exact (M.mem_sum_U _ _).mpr ⟨x,by simp,rfl⟩
  rw [o.univ] at hs
  simpa only [spaceSum,Finset.iSup_insert,Finset.iSup_singleton,sup_assoc] using hs

theorem rd_pair (h : M.Valid) {i j l : Sensor} (o : Order3 i j l) :
    M.rd (M.U i ⊔ M.U j) = M.Q := by
  have h₀ : M.T ⊔ (M.U i ⊔ M.U j) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,rfl⟩ := M.surjective_A_of_surjective h.2.2.2.2.2 z
    obtain ⟨y,hy⟩ := h.2.2.2.2.1 l (x l)
    refine Submodule.mem_sup.mpr ⟨M.B (M.F y),⟨_,rfl⟩,M.A (x-y.val),?_,?_⟩
    · rw [← M.spaceSum_pair]
      apply (M.mem_sum_U _ _).mpr
      refine ⟨_,?_,rfl⟩
      intro t ht
      rcases o.cases t with rfl|rfl|rfl
      · simp at ht
      · simp at ht
      · exact sub_eq_zero.mpr hy.symm
    · rw [map_sub,M.A_val,add_sub_cancel]
  have he := M.rd_sup (M.U i ⊔ M.U j)
  rw [h₀,M.dimR_T,M.dimR_top] at he
  exact add_right_cancel he

theorem K_graph (u v : Vec M.s) :
    (u,v) ∈ M.K 1 ↔ ∃ w ∈ M.U 2, M.B u - w ∈ M.U 0 ∧ M.B v - w ∈ M.U 1 := by
  rw [M.mem_K]
  constructor
  · rintro ⟨x,y,hx,hy,he,rfl,rfl⟩
    change x.val 1 = 0 at hx
    change y.val 0 = 0 at hy
    change x.val 2 = y.val 2 at he
    refine ⟨_,M.localA_mem 2 (x.val 2),?_,?_⟩
    · rw [← M.A_val, ← M.sum_localA, Fin.sum_univ_three, hx, map_zero,add_zero,
        add_sub_cancel_right]
      exact M.localA_mem _ _
    · rw [← M.A_val, ← M.sum_localA, Fin.sum_univ_three,hy,map_zero,zero_add,
        he,add_sub_cancel_right]
      exact M.localA_mem _ _
  · rintro ⟨w,⟨c,hc⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    change M.A (Pi.single 2 c) = w at hc
    change M.A (Pi.single 0 a) = M.B u - w at ha
    change M.A (Pi.single 1 b) = M.B v - w at hb
    have hx : M.A (Pi.single 0 a + Pi.single 2 c) = M.B u := by
      rw [map_add,ha,hc,sub_add_cancel]
    have hy : M.A (Pi.single 1 b + Pi.single 2 c) = M.B v := by
      rw [map_add,hb,hc,sub_add_cancel]
    obtain ⟨x,hx',hx''⟩ := M.mem_graph_iff.mp ((M.A_eq_B_iff _ _).mp hx)
    obtain ⟨y,hy',hy''⟩ := M.mem_graph_iff.mp ((M.A_eq_B_iff _ _).mp hy)
    refine ⟨x,y,?_,?_,?_,hx'',hy''⟩
    · change x.val 1 = 0
      simp [hx']
    · change y.val 0 = 0
      simp [hy']
    · change x.val 2 = y.val 2
      simp [hx',hy']

theorem coordZ_pull (i : Sensor) : M.coordZ i = M.pull (M.U i ⊔ M.H) := by
  apply SetLike.ext
  intro z
  change z ∈ M.coordZ i ↔ M.B z ∈ M.U i ⊔ M.H
  fin_cases i
  · change z ∈ M.Z 1 0 ↔ M.B z ∈ M.U 0 ⊔ M.H
    rw [M.mem_Z_one,zero_smul,M.K_graph,M.sup_H_eq Order3.base,map_zero]
    simp only [zero_sub]
    constructor
    · rintro ⟨w,hw,hu,hv⟩
      exact Submodule.mem_sup.mpr ⟨_,hu,w,⟨by simpa using hv,hw⟩,sub_add_cancel _ _⟩
    · intro h
      obtain ⟨a,ha,w,⟨hw,hw'⟩,he⟩ := Submodule.mem_sup.mp h
      exact ⟨w,hw',by rw [← he,add_sub_cancel_right];exact ha,(M.U 1).neg_mem hw⟩
  · change z ∈ M.Z 0 1 ↔ M.B z ∈ M.U 1 ⊔ M.H
    rw [M.mem_Z,zero_smul,one_smul,M.K_graph,M.sup_H_eq Order3.base.swap,map_zero]
    simp only [zero_sub]
    constructor
    · rintro ⟨w,hw,hu,hv⟩
      exact Submodule.mem_sup.mpr ⟨_,hv,w,⟨by simpa using hu,hw⟩,sub_add_cancel _ _⟩
    · intro h
      obtain ⟨a,ha,w,⟨hw,hw'⟩,he⟩ := Submodule.mem_sup.mp h
      exact ⟨w,hw',(M.U 0).neg_mem hw,by rw [← he,add_sub_cancel_right];exact ha⟩
  · change z ∈ M.Z 1 1 ↔ M.B z ∈ M.U 2 ⊔ M.H
    rw [M.mem_Z_one,one_smul,M.K_graph,M.sup_H_eq Order3.base.rot']
    constructor
    · rintro ⟨w,hw,hu,hv⟩
      exact Submodule.mem_sup.mpr ⟨w,hw,_,⟨hu,hv⟩,add_sub_cancel _ _⟩
    · intro h
      obtain ⟨w,hw,a,⟨ha,ha'⟩,he⟩ := Submodule.mem_sup.mp h
      exact ⟨w,hw,by rw [← he,add_sub_cancel_left];exact ha,by rw [← he,add_sub_cancel_left];exact ha'⟩

theorem J_pull : M.J = M.pull M.H := by
  have h : M.J = M.coordZ 0 ⊓ M.coordZ 1 := rfl
  rw [h,M.coordZ_pull,M.coordZ_pull,← M.pull_inf,M.inf_sup_H Order3.base]

end ThreeSensors.Model

end
