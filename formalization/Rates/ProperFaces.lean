module

public import Rates.OuterInterior

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


open Filter
open scoped Topology
variable {P E : Set Triple} {a : Triple}

theorem extreme_interior (h : IsExtreme ℝ P E) (ha : a ∈ E) (hi : a ∈ interior P) :
    E = P := by
  refine Set.Subset.antisymm h.subset ?_
  intro x hx
  have ht : Tendsto (fun t : ℝ => a + t • (a-x)) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun t : ℝ => a + t • (a-x)) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  obtain ⟨t,ht,hp⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  apply h.left_mem_of_mem_openSegment hx hp ha
  refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · field_simp; ring
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

variable {M : Model} (hm : M.Valid)
include hm

theorem Valid.agree_of_not_interior (h : M.outer ⊆ P) (he : ∀ a ∈ E, a ∉ interior P) :
    M.agreeOn E := by
  let := hm.prob
  have hs : M.sequential M.MSE ∩ E ⊆ M.inner ∩ E := by
    rintro a ⟨ha,hE⟩
    refine ⟨?_,hE⟩
    by_contra hn
    have ht := hm.strict_of_not_inner ha hn
    exact he a hE (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (M.open_strict.mem_nhds ht) (M.strict_le.trans h)))
  have h₁ := M.full_subset_sequential M.MSE
  have h₂ := M.full_subset_sequential M.AlmostSure
  have heq (A : Set Triple) (hu : M.inner ⊆ A) (hl : A ⊆ M.sequential M.MSE) :
      A ∩ E = M.inner ∩ E :=
    Set.Subset.antisymm (fun _ h => hs ⟨hl h.1,h.2⟩) (Set.inter_subset_inter_left _ hu)
  exact ⟨heq _ hm.inner_mse h₁,heq _ (hm.inner_mse.trans h₁) Set.Subset.rfl,
    heq _ hm.inner_ae (M.full_ae_subset_mse.trans h₁),
    heq _ (hm.inner_ae.trans h₂) M.sequential_ae_subset_mse⟩

theorem Valid.faces (h : M.outer ⊆ P) : M.boundaryExact P := by
  refine ⟨hm.agree_of_not_interior h (fun _ ha => ha.2),fun E _ he hn => ?_⟩
  exact hm.agree_of_not_interior h (fun _ hE hi => hn (extreme_interior he hE hi))

end ThreeSensors.Model

end
