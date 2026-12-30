module

public import Rates.Panel

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Exception

variable {M : Model} {q : ℚ} (h : M.Exception q)


def jointKernel (h : M.Exception q) (i j l : Sensor) :=
  h.hide i j l (coeff q i) (coeff q j) ⊓ (M.D.comp (M.slice i + M.slice j)).ker

variable {i j l : Sensor} {x : M.Blocks}
include h

theorem physical :
    ∃ p : M.Letter q →ₗ[ℝ] (M.EquationSpace ⧸ M.modulus),
      ∀ i, ∀ z ∈ M.fieldAt q i, M.modulus.mkQ z = (coeff q i:ℝ) • p (h.tagAt i z) := by
  have hk : ∀ v ∈ M.narrow q, M.letter q v = 0 → (M.modulus.mkQ.comp (M.slice 1)) v = 0 := by
    intro v hv he
    have h₁ := ((M.mem_cancel _ _).mp ((M.letter_zero hv).mp he)).1 1
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right h₁.2)
  obtain ⟨p,_,hp⟩ := factor_on (U:=⊤) hk (fun _ _ => trivial)
  refine ⟨p,fun i z hz => ?_⟩
  obtain ⟨v,hv,rfl⟩ := (M.mem_projS _ _ _).mp hz
  rw [h.tag_eq hv,hp v hv]
  change M.modulus.mkQ (v i) = (coeff q i:ℝ) • M.modulus.mkQ (v 1)
  rw [← sub_eq_zero,← map_smul,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (narrow_rel hv i)

theorem physical_sum (hx : x ∈ h.hide i j l (coeff q i) (coeff q j)) :
    x i + x j ∈ M.modulus := by
  obtain ⟨hm,he⟩ := h.mem_hide.mp hx
  obtain ⟨hi,hj,_⟩ := M.mem_panel.mp hm
  obtain ⟨p,hp⟩ := h.physical
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change M.modulus.mkQ (x i + x j) = 0
  rw [map_add,hp i _ hi,hp j _ hj,← map_smul p,← map_smul p,← map_add]
  exact (congrArg p he).trans (map_zero _)

theorem q_bound (i j l : Sensor) :
    dimR (h.hide i j l (coeff q i) (coeff q j)) - dimR (h.jointKernel i j l) ≤ M.qSmall := by
  let f := M.D.comp (M.slice i + M.slice j)
  let A := h.hide i j l (coeff q i) (coeff q j)
  have he : A.map f ≤ (M.edgeSum M.small).map M.D := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (h.physical_sum hx)
    have hu' : M.D u = 0 := by rw [← LinearMap.mem_ker,M.ker_D];exact hu
    refine ⟨v,hv,?_⟩
    change M.D v = M.D (x i + x j)
    rw [← he,map_add,hu',zero_add]
  change dimR A - dimR (A ⊓ f.ker) ≤ dimR _
  rw [← dimR_map f A,add_sub_cancel_right]
  exact dimR_mono he

theorem joint_vanish (i j l : Sensor) : h.jointKernel i j l ≤ M.vanish l := by
  rintro x ⟨hm,he⟩
  rw [M.vanish_eq,(M.mem_panel.mp hm.1).2.2]
  apply M.complete_zero
  apply M.ker_D.le
  exact he

variable (o : Order3 i j l)
include o

theorem joint_N : h.jointKernel i j l ⊓ M.N = M.side M.small l := by
  apply le_antisymm
  · rintro x ⟨hm,hn⟩
    obtain ⟨ha,hb,he⟩ := M.mem_panel.mp hm.1.1
    refine ⟨(M.mem_cancel _ _).mpr ⟨fun t => ?_,((M.mem_cancel _ _).mp hn).2⟩,h.joint_vanish _ _ _ hm⟩
    rcases o.cases t with rfl|rfl|rfl
    · exact M.field_le h _ ha
    · exact M.field_le h _ hb
    rw [he]
    exact M.complete_mem _ _
  intro x hx
  have hn := M.side_in_net _ o.rot' hx
  have hh := M.small_net_le hn
  have hv : x l = 0 := hx.2
  have hsum := ((M.mem_cancel _ _).mp hh).2
  rw [o.sum,hv,add_zero] at hsum
  have hw := ((M.mem_cancel _ _).mp hn).1
  refine ⟨⟨h.blank_le _ _ _ _ _ (h.mem_blank.mpr ⟨M.mem_panel.mpr
    ⟨M.node_field _ _ (hw i),M.node_field _ _ (hw j),by rw [hsum,map_zero,hv]⟩,
    (h.tag_zero (M.node_field _ _ (hw i))).mpr (hw i),
    (h.tag_zero (M.node_field _ _ (hw j))).mpr (hw j)⟩),?_⟩,hh⟩
  change M.D (x i + x j) = 0
  rw [hsum,map_zero]

theorem equal_sup :
    h.blank i j l ⊔ (M.narrow q).map (M.clipPair o) = h.hide i j l 1 (-1) := by
  have hu : (M.narrow q).map (M.clipPair o) ≤ h.hide i j l 1 (-1) := by
    rintro _ ⟨x,hx,rfl⟩
    apply h.mem_equal.mpr
    exact ⟨M.clip_mem o hx,by rw [h.probe_eq,h.probe_eq,M.clip_i,M.clip_j,h.tag_eq hx,h.tag_eq hx]⟩
  refine le_antisymm (sup_le (h.blank_le ..) hu) ?_
  intro x hx
  obtain ⟨v,hv,he⟩ := (M.letter_onto q).ge (show h.probe i x ∈ (⊤ : Submodule ℝ (M.Letter q)) from trivial)
  let y := M.clipPair o v
  have hy : y ∈ (M.narrow q).map (M.clipPair o) := ⟨_,hv,rfl⟩
  have hz := (h.mem_equal.mp ((h.hide i j l 1 (-1)).sub_mem hx (hu hy)))
  have hw : h.probe i (x-y) = 0 := by
    rw [map_sub,show h.probe i y = M.letter q v from by rw [h.probe_eq,show y i = v i from
      M.clip_i o v,h.tag_eq hv],he,sub_self]
  exact Submodule.mem_sup.mpr ⟨x-y,h.mem_blank.mpr ⟨hz.1,hw,hz.2.symm.trans hw⟩,y,hy,sub_add_cancel _ _⟩

theorem equal_inf :
    h.blank i j l ⊓ (M.narrow q).map (M.clipPair o) = (M.net M.small).map (M.clipPair o) := by
  refine le_antisymm ?_ (le_inf ?_ (Submodule.map_mono (M.net_narrow q)))
  · rintro _ ⟨hx,v,hv,rfl⟩
    have hz := (h.mem_blank.mp hx).2.1
    rw [h.probe_eq,M.clip_i,h.tag_eq hv] at hz
    exact ⟨v,(M.letter_zero hv).mp hz,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  have hw := M.net_narrow q hv
  apply h.mem_blank.mpr
  rw [h.probe_eq,h.probe_eq,M.clip_i,M.clip_j,h.tag_eq hw,h.tag_eq hw,(M.letter_zero hw).mpr hv]
  exact ⟨M.clip_mem o hw,rfl,rfl⟩

end ThreeSensors.Model.Exception

end
