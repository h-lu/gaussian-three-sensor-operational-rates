module

public import Rates.Duo

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem dim_panel (q : ℚ) :
    dimR (M.panel q i j l) = dimR (M.fieldAt q i) + dimR (M.fieldAt q j) := by
  have he := M.dim_projS (M.panel q i j l) i
  have ht := M.dim_projS (M.panel q i j l ⊓ M.vanish i) j
  have hp : M.projS (M.panel q i j l ⊓ M.vanish i) j = M.fieldAt q j := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩;exact (M.mem_panel.mp hx.1).2.1
    intro z hz
    obtain ⟨x,hx,hi,hj⟩ := Exception.panel_fill o (zero_mem _) hz
    exact ⟨x,⟨hx,hi⟩,hj⟩
  have hu : M.panel q i j l ⊓ M.vanish i ⊓ M.vanish j = ⊥ := by
    apply bot_unique
    rintro x ⟨⟨hx,hi⟩,hj⟩
    have hl := (M.mem_panel.mp hx).2.2
    change x i = 0 at hi
    change x j = 0 at hj
    rw [hi,hj,add_zero,map_zero] at hl
    change x = 0
    funext t
    rcases o.cases t with rfl|rfl|rfl <;> assumption
  rw [hp,hu,dimR_bot,add_zero] at ht
  rw [M.panel_proj o,← ht] at he
  exact he.symm

variable {M} {q : ℚ}

omit o in
theorem Exception.dim_field (h : M.Exception q) (i : Sensor) :
    dimR (M.fieldAt q i) - dimR (M.node M.small i) = M.rankLetter q := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  have h₁ := M.dim_projS (M.narrow q) i
  have h₂ := M.dim_projS (M.net M.small) i
  rw [narrow_side h] at h₁
  rw [M.net_inf _ o,M.proj_net _ o] at h₂
  unfold fieldAt
  linarith [M.letter_rank q]

theorem Exception.dim_blank (h : M.Exception q) :
    dimR (h.blank i j l) = dimR (M.node M.small i) + dimR (M.node M.small j) := by
  have hf := h.blank_dim o
  rw [M.dim_panel o] at hf
  linarith [h.dim_field i,h.dim_field j]

namespace FiniteRun
variable {Ω : Type*} (R : M.FiniteRun Ω)
open FD

theorem blank_lower (h : M.Exception q) :
    Allow R.D.w (fun t => R.psi i (M.net M.small) t + R.psi j (M.net M.small) t)
      (R.potential i j (h.blank i j l)) := by
  have hu : h.blank i j l ≤ M.Y := inf_le_left.trans (inf_le_left.trans (M.panel_le o h))
  have hv := M.small_net_le.trans M.N_le
  have hi := R.single_proj hu hv (i:=i) (by rw [h.blank_proj o,M.proj_net _ o])
  have hj := R.single_proj hu hv (i:=j) (by rw [← h.blank_swap i j l,h.blank_proj o.swap,M.proj_net _ o.rot])
  refine (hi.add hj).imp fun t => ?_
  have hh : R.pairInfo i j (h.blank i j l) t ≤
      R.single i (h.blank i j l) t + R.single j (h.blank i j l) t := h_subadd _ _ _
  rw [psi,psi,potential,h.dim_blank o,M.proj_net _ o,M.proj_net _ o.rot]
  linarith

theorem net_surplus :
    Allow R.D.w (fun t => R.phi (M.net M.small) t + R.psi i (M.side M.small l) t)
      (fun t => R.psi i (M.net M.small) t + R.psi j (M.net M.small) t +
        R.D.scale t * M.rd M.C₀) := by
  let A := M.side M.small i ⊔ M.side M.small l
  let B := M.net M.small
  have hab : A ≤ B := sup_le (M.side_in_net _ o) (M.side_in_net _ o.rot')
  have hb := M.small_net_le.trans M.N_le
  have ha : M.projS A i ≤ M.projS (M.side M.small l) i := by
    unfold A projS
    rw [Submodule.map_sup]
    exact sup_le ((M.projS_bot (show M.side M.small i ≤ M.vanish i from inf_le_right)).le.trans
      bot_le) le_rfl
  have hi := R.single_proj (hab.trans hb) ((M.side_in_net _ o.rot').trans hb) ha
  have hj := R.loss_nonneg hb j
  have hc := R.super A (M.side M.small j)
  unfold A at hc
  rw [M.net_eq _ o.swap,M.adjacent_side _ o.swap] at hc
  have hs := R.shared_charge o.swap M.small_le
  rw [M.small_shared] at hs hc
  have hd := dimR_law A (M.side M.small j)
  unfold A at hd
  rw [M.net_eq _ o.swap,M.adjacent_side _ o.swap,M.dim_pairG] at hd
  have he : dimR (M.side M.small j) - dimR (M.shared M.small) =
      dimR (M.projS B i) - dimR (M.projS (M.side M.small l) i) := by
    unfold B
    rw [M.proj_net _ o,M.side_proj _ o.rot',M.dim_node o _]
    rw [side,M.cancel_vanish o.swap,M.dim_pairG]
    ring
  refine ((((hi.add hj).add hc).add hs).add (R.inc hab i)).imp fun t => ?_
  simp only [Pi.zero_apply,psi,phi,loss,M.net_inf _ o.rot,A,B]
  unfold B at he
  have hj' := M.dim_projS (M.net M.small) j
  rw [M.net_inf _ o.rot] at hj'
  linarith [congrArg (R.D.scale t * ·) hd,congrArg (R.D.scale t * ·) he,
    congrArg (R.D.scale t * ·) hj']

end FiniteRun

end ThreeSensors.Model

end
