module

public import Rates.Channels
public import Rates.DigitRecover

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor.Channels


open Projection MeasureTheory
variable {M : Model} {q : ℚ} {r : ℕ} {C : M.CycleFactor q r} (U : C.Channels)


open Packing
variable [NeZero r] {B : ℕ}

def correction (B : ℕ) (w : Coords r) := store B w - w

def direction (i : Sensor) :=
  (M.reading i).comp (if i = U.σ 0 then U.L else U.R)

def modified (B : ℕ) (i : Sensor) (v : Vec (M.m i)) :=
  v + U.direction i (correction B (U.f i v))

theorem bounded_modification :
    ∃ D : ℝ, ∀ B : ℕ, 0 < B →
    ∃ A : M.Modification D, ∀ i, A.g i = U.modified B i := by
  choose K hK hk using fun i => upper_linear (U.direction i)
  choose J hJ hj using fun i => upper_linear (U.coord i)
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i => 1 + K i * (2*J i + 1))
  refine ⟨D,fun B hB => ⟨⟨U.modified B,?_,?_⟩,fun i => rfl⟩⟩
  · intro i
    exact measurable_id.add ((U.direction i).continuous_of_finiteDimensional.measurable.comp
      (((store_measurable B r).sub measurable_id).comp (U.f i).continuous_of_finiteDimensional.measurable))
  intro i x
  let w := U.coord i x
  have hv : ‖correction B w‖ ≤ (2*J i+1)*(‖x‖+1) := by
    refine (norm_sub_le _ _).trans ?_
    have hw : ‖w‖ ≤ J i * ‖x‖ := hj i x
    linarith only [hw,store_norm hB w,hJ i,norm_nonneg x]
  refine le_trans (norm_add_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hD (Set.mem_range_self i)) (by positivity)))
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add ((norm_le_pi_norm x.val i).trans (le_add_of_nonneg_right zero_le_one))
    ((hk _ _).trans (mul_le_mul_of_nonneg_left hv (hK i).le))

def change (B : ℕ) (x y : M.X) := x-y +
  U.L (correction B (U.input x).1.1 - correction B (U.input y).1.1) +
  U.R (correction B (U.input x).1.2 - correction B (U.input y).1.2)

theorem correction_gap {u v : Input r} (h : Same B u v) :
    correction B u.1.1 - correction B v.1.1 + (correction B u.1.2 - correction B v.1.2) =
      correction B u.2 - correction B v.2 := by
  unfold correction
  linear_combination (norm:=abel) h.store_gap - h.src + h.dst

theorem readings {x y : M.X} (h : Same B (U.input x) (U.input y)) (i) :
    M.reading i (U.change B x y) =
    U.modified B i (M.reading i x) - U.modified B i (M.reading i y) := by
  have o := Order3.of_perm U.σ
  rw [change,map_add,map_add,map_sub (M.reading i)]
  rcases o.cases i with rfl|rfl|rfl
  · rw [U.noR,add_zero]
    simp only [modified,direction,ite_true,input,coord,LinearMap.comp_apply,map_sub (M.reading _),
      map_sub U.L]
    abel
  · rw [U.noL,add_zero]
    simp only [modified,direction,o.ij.symm,ite_false,input,coord,LinearMap.comp_apply,
      map_sub (M.reading _),map_sub U.R]
    abel
  rw [U.joint,add_assoc,← map_add,← map_add,correction_gap h]
  simp only [modified,direction,o.il.symm,ite_false,input,coord,LinearMap.comp_apply,
    map_sub (M.reading _),map_sub U.R]
  abel

theorem value (B : ℕ) (x y : M.X) :
    M.F (U.change B x y) = M.F x - M.F y +
      C.embed (stored B (U.input x) - stored B (U.input y) -
        (demand (U.input x) - demand (U.input y))) := by
  rw [change,map_add,map_add,map_sub M.F,U.left,U.right,add_assoc,← sub_eq_add_neg,← map_sub C.embed]
  congr 2
  unfold correction stored demand
  abel

theorem projected (B : ℕ) (x y : M.X) :
    C.proj (M.F (U.change B x y)) = stored B (U.input x) - stored B (U.input y) := by
  rw [U.value,map_add,C.retract,map_sub,U.observed,U.observed]
  abel

theorem restored (B : ℕ) (x y : M.X) :
    C.restore 0 ((C.residual 0).F (U.change B x y)) = M.F (U.change B x y) := by
  change C.restore 0 (C.erase 0 _) = _
  rw [C.restore_erase,C.component_eval,U.projected,Pi.sub_apply,stored_zero,stored_zero,
    sub_self,map_zero,sub_zero]

end ThreeSensors.Model.CycleFactor.Channels

end
