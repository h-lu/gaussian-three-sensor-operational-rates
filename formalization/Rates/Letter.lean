module

public import Rates.SlackRows
public import Rates.Within
public import Rates.Tree

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


def activeImage (q : ℚ) := (M.narrow q).map (M.net M.small).mkQ
abbrev rankLetter (q : ℚ) := finrank ℝ (M.activeImage q)
abbrev Letter (q : ℚ) := Coords (M.rankLetter q)
def fieldAt (q : ℚ) (i : Sensor) := M.projS (M.narrow q) i

theorem field_le {q : ℚ} (h : M.Exception q) (i : Sensor) : M.fieldAt q i ≤ M.small i :=
  (M.projS_mono ((narrow_small h).trans (M.cancel_le M.small)) i).trans (M.projS_le _ _)

theorem node_field (q : ℚ) (i : Sensor) : M.node M.small i ≤ M.fieldAt q i := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  rw [← M.proj_net M.small o]
  exact M.projS_mono (M.net_narrow q) _

theorem letter_section (q : ℚ) :
    ∃ v : M.Blocks →ₗ[ℝ] M.Letter q, (M.narrow q).map v = ⊤ ∧
      ∀ x ∈ M.narrow q, v x = 0 ↔ x ∈ M.net M.small := by
  let K := M.net M.small
  let e := (coordEquiv (M.activeImage q)).symm
  obtain ⟨p,hp⟩ := e.toLinearMap.exists_extend
  have he (x) (hx : x ∈ M.narrow q) :
      p (K.mkQ x) = e ⟨K.mkQ x,⟨x,hx,rfl⟩⟩ :=
    DFunLike.congr_fun hp (⟨_,x,hx,rfl⟩ : M.activeImage q)
  refine ⟨p.comp K.mkQ,?_,fun x hx => ?_⟩
  · apply top_unique
    intro y _
    obtain ⟨⟨z,x,hx,rfl⟩,rfl⟩ := e.surjective y
    exact ⟨x,hx,he x hx⟩
  rw [LinearMap.comp_apply,he x hx,e.map_eq_zero_iff,Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero K

def letter (q : ℚ) := (M.letter_section q).choose

theorem letter_onto (q : ℚ) : (M.narrow q).map (M.letter q) = ⊤ :=
  (M.letter_section q).choose_spec.1

theorem letter_zero {q : ℚ} {x} (hx : x ∈ M.narrow q) :
    M.letter q x = 0 ↔ x ∈ M.net M.small := (M.letter_section q).choose_spec.2 _ hx

theorem letter_rank (q : ℚ) :
    dimR (M.narrow q) - dimR (M.net M.small) = M.rankLetter q := by
  have he := dimR_map (M.net M.small).mkQ (M.narrow q)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (M.net_narrow q)] at he
  exact sub_eq_of_eq_add he.symm

theorem via_sensor {q : ℚ} (h : M.Exception q) (i : Sensor) :
    ∃ f : M.EquationSpace →ₗ[ℝ] M.Letter q, ∀ x ∈ M.narrow q, f (x i) = M.letter q x := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  obtain ⟨p,_,he⟩ := factor_on (f:=M.slice i) (g:=M.letter q) (P:=M.narrow q) (U:=⊤)
    (fun x hx h0 => (M.letter_zero hx).mpr ((M.side_in_net M.small o)
      ((narrow_side h i).le ⟨hx,h0⟩))) (fun _ _ => trivial)
  exact ⟨p,he⟩

variable {M} {q : ℚ} (h : M.Exception q)
namespace Exception

def tagAt (h : M.Exception q) (i : Sensor) := (M.via_sensor h i).choose

include h
theorem tag_eq {x} (hx : x ∈ M.narrow q) (i : Sensor) : h.tagAt i (x i) = M.letter q x :=
  (M.via_sensor h i).choose_spec x hx

theorem tag_zero {i : Sensor} {z} (hz : z ∈ M.fieldAt q i) :
    h.tagAt i z = 0 ↔ z ∈ M.node M.small i := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  constructor
  · obtain ⟨x,hx,rfl⟩ := (M.mem_projS _ _ _).mp hz
    rw [h.tag_eq hx,M.letter_zero hx,← M.proj_net _ o]
    exact fun he => ⟨x,he,rfl⟩
  · rw [← M.proj_net _ o]
    rintro ⟨x,hx,rfl⟩
    exact (h.tag_eq (M.net_narrow q hx) i).trans ((M.letter_zero (M.net_narrow q hx)).mpr hx)

theorem tag_full (i : Sensor) (z : M.Letter q) :
    ∃ y ∈ M.fieldAt q i, h.tagAt i y = z := by
  obtain ⟨x,hx,rfl⟩ := (M.letter_onto q).ge (show z ∈ (⊤ : Submodule ℝ (M.Letter q)) from trivial)
  exact ⟨x i,⟨x,hx,rfl⟩,h.tag_eq hx i⟩

end Exception

end ThreeSensors.Model

end
