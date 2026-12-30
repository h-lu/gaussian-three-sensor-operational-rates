module

public import Rates.Shifted

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


variable {i j l : Sensor} (o : Order3 i j l)

theorem same_rise {u v : M.Blocks} (hu : u ∈ M.Y) (hv : v ∈ M.Y) (he : u i = v i) :
    M.reading i (M.rise u) = M.reading i (M.rise v) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  exact M.rise_zero (M.Y.sub_mem hu hv) (by rw [Pi.sub_apply,he,sub_self])

include o
def spliceParts : (M.X × M.X) →ₗ[ℝ] M.Blocks where
  toFun x := o.put (M.parts x.1 i) (M.parts x.2 j) 0
  map_add' x y := by
    funext a
    rcases o.cases a with rfl|rfl|rfl <;> simp
  map_smul' k x := by
    funext a
    rcases o.cases a with rfl|rfl|rfl <;> simp

def splice : (M.X × M.X) →ₗ[ℝ] M.X :=
  M.rise.comp ((M.clipPair o).comp (M.spliceParts o))

theorem splice_read {u v : M.Blocks} (hu : u ∈ M.Y) (hv : v ∈ M.Y) (hi : u i ∈ M.small i)
    (hj : v j ∈ M.small j) :
    M.reading i (M.splice o (M.rise u,M.rise v)) = M.reading i (M.rise u) ∧
    M.reading j (M.splice o (M.rise u,M.rise v)) = M.reading j (M.rise v) := by
  let w := M.clipPair o (M.spliceParts o (M.rise u,M.rise v))
  have ha : w i = u i := by
    unfold w
    rw [M.clip_i]
    simp [spliceParts,M.parts_rise hu]
  have hb : w j = v j := by
    unfold w
    rw [M.clip_j]
    simp [spliceParts,M.parts_rise hv]
  have hc : w l = M.complete l (u i + v j) := by
    unfold w at *
    rw [M.clip_i] at ha
    rw [M.clip_j] at hb
    rw [M.clip_l,ha,hb]
  have hw : w ∈ M.Y := by
    rw [Y,M.mem_possible,o.sum,ha,hb,hc]
    refine ⟨?_,M.ker_D.ge (M.complete_sum _ (M.commonImage.add_mem hi.2 hj.2))⟩
    intro t
    rcases o.cases t with rfl|rfl|rfl
    · rw [ha]; exact hi.1
    · rw [hb]; exact hj.1
    · rw [hc]; exact (M.complete_mem _ _).1
  exact ⟨M.same_rise hw hu ha,M.same_rise hw hv hb⟩

variable {M} {q : ℚ} (h : M.Exception q)
include h

theorem Exception.move_i (a : M.Movement q i) (b : M.Movement q j) :
    M.reading i (M.move q o (a,b)) = M.reading i (M.move q o (a,0)) :=
  M.same_rise (M.panel_le o h (M.supply_mem _ _ _)) (M.panel_le o h (M.supply_mem _ _ _))
    (by rw [M.supply_i,M.supply_i])

theorem Exception.move_j (a : M.Movement q i) (b : M.Movement q j) :
    M.reading j (M.move q o (a,b)) = M.reading j (M.move q o (0,b)) :=
  M.same_rise (M.panel_le o h (M.supply_mem _ _ _)) (M.panel_le o h (M.supply_mem _ _ _))
    (by rw [M.supply_j,M.supply_j])

theorem Exception.move_flip (a : M.Movement q i) (b : M.Movement q j) (c : M.Movement q l) :
    M.reading i (M.move q o.flip (a,c)) = M.reading i (M.move q o (a,b)) :=
  M.same_rise (M.panel_le o.flip h (M.supply_mem _ _ _)) (M.panel_le o h (M.supply_mem _ _ _))
    (by rw [M.supply_i,M.supply_i])

theorem Exception.move_rotate (a : M.Movement q i) (b : M.Movement q j) (c : M.Movement q l) :
    M.reading j (M.move q o.rot (b,c)) = M.reading j (M.move q o (a,b)) :=
  M.same_rise (M.panel_le o.rot h (M.supply_mem _ _ _)) (M.panel_le o h (M.supply_mem _ _ _))
    (by rw [M.supply_i,M.supply_j])

theorem Exception.move_last (a : M.Movement q i) (b : M.Movement q j) (c : M.Movement q l) :
    M.reading l (M.move q o.rot (b,c)) = M.reading l (M.move q o.flip (a,c)) :=
  M.same_rise (M.panel_le o.rot h (M.supply_mem _ _ _)) (M.panel_le o.flip h (M.supply_mem _ _ _))
    (by rw [M.supply_j,M.supply_j])

theorem Exception.splice_ok (a : M.Movement q i) (b : M.Movement q j) (c : M.Movement q l) :
    M.reading j (M.splice o.rot (M.move q o.flip (a,c),M.move q o (a,b))) =
      M.reading j (M.move q o.flip (a,c)) ∧
    M.reading l (M.splice o.rot (M.move q o.flip (a,c),M.move q o (a,b))) =
      M.reading l (M.move q o (a,b)) :=
  M.splice_read o.rot (M.panel_le o.flip h (M.supply_mem _ _ _)) (M.panel_le o h (M.supply_mem _ _ _))
    (by rw [M.supply_l];exact M.complete_mem _ _) (by rw [M.supply_l];exact M.complete_mem _ _)

end ThreeSensors.Model

end
