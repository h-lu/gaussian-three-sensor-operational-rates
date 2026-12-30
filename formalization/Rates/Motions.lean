module

public import Rates.MeshPrior

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


variable (q : ℚ)
abbrev width (i : Sensor) := finrank ℝ (M.fieldAt q i)
abbrev Movement (i : Sensor) := Coords (M.width q i)
abbrev Change (m : ℕ) (i : Sensor) := BoxPoint (M.width q i) m

def direction (i : Sensor) : M.Movement q i →ₗ[ℝ] M.EquationSpace :=
  (M.fieldAt q i).subtype.comp (coordEquiv (M.fieldAt q i)).toLinearMap

theorem direction_inj (i : Sensor) : Function.Injective (M.direction q i) :=
  Subtype.val_injective.comp (coordEquiv _).injective

theorem direction_mem (i : Sensor) (x) : M.direction q i x ∈ M.fieldAt q i :=
  (coordEquiv _ x).property

variable {i j l : Sensor} (o : Order3 i j l)
include o

def supply : (M.Movement q i × M.Movement q j) →ₗ[ℝ] M.Blocks where
  toFun x := o.put (M.direction q i x.1) (M.direction q j x.2)
    (M.complete l (M.direction q i x.1 + M.direction q j x.2))
  map_add' x y := by
    funext t
    rcases o.cases t with rfl|rfl|rfl <;> simp only [Order3.put₁,Order3.put₂,Order3.put₃,Pi.add_apply,Prod.fst_add,Prod.snd_add,map_add]
    exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    funext t
    rcases o.cases t with rfl|rfl|rfl <;> simp only [Order3.put₁,Order3.put₂,Order3.put₃,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,map_smul]
    rw [← smul_add,map_smul]

@[simp] theorem supply_i (x) : M.supply q o x i = M.direction q i x.1 := o.put₁ _ _ _
@[simp] theorem supply_j (x) : M.supply q o x j = M.direction q j x.2 := o.put₂ _ _ _
@[simp] theorem supply_l (x) : M.supply q o x l =
    M.complete l (M.direction q i x.1 + M.direction q j x.2) := o.put₃ _ _ _

theorem supply_mem (x) : M.supply q o x ∈ M.panel q i j l := by
  rw [M.mem_panel,M.supply_i,M.supply_j,M.supply_l]
  exact ⟨M.direction_mem _ _ _,M.direction_mem _ _ _,rfl⟩

def move : (M.Movement q i × M.Movement q j) →ₗ[ℝ] M.X :=
  M.rise.comp (M.supply q o)

theorem move_le : (M.move q o).range ≤ M.foot (M.panel q i j l) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,M.supply_mem q o x,rfl⟩

variable {M q}
theorem Exception.move_parts (h : M.Exception q) (x) :
    M.parts (M.move q o x) = M.supply q o x := M.parts_rise (M.panel_le o h (M.supply_mem q o x))

theorem Exception.move_inj (h : M.Exception q) : Function.Injective (M.move q o) := by
  intro x y he
  have hh := congrArg M.parts he
  rw [h.move_parts o,h.move_parts o] at hh
  exact Prod.ext (M.direction_inj q i (by simpa using congrFun hh i))
    (M.direction_inj q j (by simpa using congrFun hh j))

omit o in
def Exception.value (h : M.Exception q) (i : Sensor) := (h.tagAt i).comp (M.direction q i)

omit o in
def Exception.digit (h : M.Exception q) (i : Sensor) {m : ℕ} (n : ℕ) (x : M.Change q m i) :=
  Quantize.snap n (h.value i (BoxPoint.val n x))

omit o in
def Exception.draw (h : M.Exception q) (i : Sensor) {m : ℕ} (n : ℕ)
    (P : Setoid (M.Change q m i)) : FD.Draw (M.Letter q) where
  I := M.Change q m i
  val := h.digit i n
  lab := P

end ThreeSensors.Model

end
