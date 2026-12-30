module

public import Rates.Allocation

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


section
variable (M : Model)
def fixedD (i : Sensor) := M.N ⊓ (M.D.comp (M.slice i)).ker

theorem proj_fixedD {i j l : Sensor} (o : Order3 i j l) :
    M.projS (M.fixedD i) i = M.Ni i ⊓ M.D.ker := by
  rw [← M.proj_N o]
  ext a
  constructor
  · rintro ⟨x,⟨hx,hd⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hd⟩
  · rintro ⟨⟨x,hx,rfl⟩,hd⟩
    exact ⟨x,⟨hx,hd⟩,rfl⟩

theorem inf_fixedD (i : Sensor) : M.fixedD i ⊓ M.vanish i = M.Ki i := by
  rw [fixedD,vanish,inf_assoc,inf_eq_right.mpr ((M.slice i).ker_le_ker_comp M.D)]
  rfl

theorem dim_fixedD {i j l : Sensor} (o : Order3 i j l) :
    dimR M.N - dimR (M.fixedD i) = M.kap i := by
  have h := dimR_map (M.D.comp (M.slice i)) M.N
  rw [Submodule.map_comp,← show M.projS M.N i = M.N.map (M.slice i) from rfl,M.proj_N o] at h
  exact sub_eq_of_eq_add h.symm

theorem cancel_coordinate {i j l : Sensor} (o : Order3 i j l) :
    M.cancel (o.put (M.Ni i) (M.U j ⊓ M.U l) ⊥) = M.pairG l M.C₀ := by
  let L := o.put (M.Ni i) (M.U j ⊓ M.U l) ⊥
  have hv : M.cancel L ≤ M.vanish l := by
    intro x hx
    exact ((M.mem_cancel_put o _ _ _ x).mp hx).2.2.1
  have he : M.Ni i ⊓ (M.U j ⊓ M.U l) = M.C₀ := by
    rw [M.Ni_eq o,M.C₀_eq o,inf_assoc,inf_assoc,inf_eq_right.mpr
      (show M.U j ⊓ M.U l ≤ M.U j ⊔ M.U l from inf_le_left.trans le_sup_left)]
  change M.cancel L = _
  rw [← inf_eq_left.mpr hv,M.cancel_vanish o.rot']
  simp only [L,Order3.put₁,Order3.put₂,he]

theorem rd_coordinate {i j l : Sensor} (o : Order3 i j l) :
    M.rd (M.Ni i ⊔ M.U j ⊓ M.U l) ≤ M.rd M.H + M.eDir (.axis i) := by
  rw [eDir,M.E_axis,add_sub_cancel]
  apply M.rd_mono
  rw [sup_comm,M.H_eq o]
  exact sup_le_sup_right le_sup_right _
end

namespace FiniteRun
open FD
variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)


variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem coord_first :
    Allow R.D.w (R.phi M.N) (fun t => R.D.scale t * M.kap i + R.phi (M.Ki i) t) := by
  let A := M.Ni i ⊓ M.D.ker
  have ha : A ≤ M.U i := inf_le_left.trans inf_le_left
  have hz : M.rd A = 0 := by
    have he : A.map M.D = ⊥ := by
      apply bot_unique
      rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    rw [rd,he,dimR_bot]
  have h₁ := R.single_only o ha
  have hG : M.fixedD i ≤ M.N := inf_le_left
  have hY := hG.trans M.N_le
  have h₂ := R.single_proj (M.possible_mono (M.put_le o ha bot_le bot_le)) hY
    ((M.projS_le (o.put A ⊥ ⊥) i).trans (by rw [M.proj_fixedD o,Order3.put₁]))
  have h₃ := R.loss_nonneg hY i
  have h₄ := R.incr_le hG
  rw [M.dim_fixedD o] at h₄
  have hd := M.dim_projS (M.fixedD i) i
  rw [M.proj_fixedD o,M.inf_fixedD] at hd
  rw [hz] at h₁
  refine (((h₁.add h₂).add h₃).add h₄).imp fun t => ?_
  simp only [Pi.zero_apply,phi,loss,M.inf_fixedD,A]
  linarith [congrArg (R.D.scale t * ·) hd]

omit o in
theorem two_info :
    Allow R.D.w (fun t => R.single i M.N t + R.single j (M.Ki i) t) (R.joint M.N) := by
  have hz := R.single_zero ((M.Ki_le i).trans M.N_le)
    (show M.Ki i ≤ M.vanish i from inf_le_right)
  refine ((R.inc (M.Ki_le i) i).add hz).imp fun t => ?_
  rw [Pi.zero_apply]
  linarith [R.single_joint j (M.Ki i) t]

theorem coord_second (hm : M.Valid) :
    Allow R.D.w (R.phi M.N)
      (fun t => R.D.scale t * (M.rd M.H + M.eDir (.axis i) + M.rd M.C₀)) := by
  let L := o.put (M.Ni i) (M.U j ⊓ M.U l) ⊥
  let A := M.possible L
  have hr : L ≤ M.U := M.put_le o inf_le_left inf_le_left bot_le
  have ha : A ≤ M.Y := M.possible_mono hr
  have hi := R.single_proj ha M.N_le ((M.projS_le L i).trans
    (show L i ≤ M.projS M.N i by simp [L,M.proj_N o]))
  have hj := R.single_proj ha ((M.Ki_le i).trans M.N_le) ((M.projS_le L j).trans
    (show L j ≤ M.projS (M.Ki i) j by simp [L,M.proj_Ki o]))
  have hz := R.single_zero ha (show A ≤ M.vanish l by
    intro x hx
    have he := ((M.mem_possible L x).mp hx).1 l
    rw [show L l = ⊥ from o.put₃ _ _ _] at he
    exact he)
  have ht := R.recover_le ha
  rw [show A ⊓ M.N = M.pairG l M.C₀ by
    rw [show A = M.possible L from rfl,M.possible_inf_N hr];exact M.cancel_coordinate o] at ht
  have hc := R.pair_charge o.rot' (M.C₀_le i) (M.C₀_le j)
  have hd : dimR A = dimR M.N - M.rd (M.Ni i ⊔ M.U j ⊓ M.U l) := by
    rw [show A = M.possible L from rfl,M.dim_possible o,M.dim_N hm]
    simp [L,M.dimR_Ni o hm]
  refine (((((hi.add hj).add hz).add (R.two_info (i:=i) (j:=j))).add ht).add hc).imp fun t => ?_
  simp only [Pi.zero_apply,phi,hd]
  linarith [R.joint_sub o A t,mul_le_mul_of_nonneg_left (M.rd_coordinate o) (R.D.scale_nonneg t)]

end ThreeSensors.Model.FiniteRun

end
