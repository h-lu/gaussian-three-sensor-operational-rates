module

public import Rates.Letter

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


theorem choose_completion (i : Sensor) :
    ∃ f : M.EquationSpace →ₗ[ℝ] M.EquationSpace,
      (∀ x, f x ∈ M.small i) ∧ (∀ x ∈ M.commonImage, x + f x ∈ M.T) ∧
      ∀ x ∈ M.T, f x = 0 := by
  obtain ⟨k,hk,he⟩ := lift_on M.D (M.small i)
  refine ⟨-(k.comp M.D),fun x => neg_mem (hk _),?_,?_⟩
  · intro x hx
    rw [M.common_complete i] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    have hu' : M.D u = 0 := by rw [← LinearMap.mem_ker,M.ker_D];exact hu
    change u+v + -(k (M.D (u+v))) ∈ M.B.range
    apply M.ker_D.le
    rw [LinearMap.mem_ker,map_add,map_neg,map_add,hu',zero_add,he _ ⟨_,hv,rfl⟩,
      add_neg_cancel]
  · intro x hx
    have h : M.D x = 0 := by rw [← LinearMap.mem_ker,M.ker_D];exact hx
    change -(k (M.D x)) = 0
    rw [h,map_zero,neg_zero]

def complete (i : Sensor) := (M.choose_completion i).choose

theorem complete_mem (i : Sensor) (x) : M.complete i x ∈ M.small i :=
  (M.choose_completion i).choose_spec.1 x

theorem complete_sum (i : Sensor) {x} (hx : x ∈ M.commonImage) : x + M.complete i x ∈ M.T :=
  (M.choose_completion i).choose_spec.2.1 x hx

theorem complete_zero (i : Sensor) {x} (hx : x ∈ M.T) : M.complete i x = 0 :=
  (M.choose_completion i).choose_spec.2.2 x hx

def panel (q : ℚ) (i j l : Sensor) : M.Family :=
  (M.fieldAt q i).comap (M.slice i) ⊓ (M.fieldAt q j).comap (M.slice j) ⊓
    (M.slice l - (M.complete l).comp (M.slice i + M.slice j)).ker

variable {i j l : Sensor} {q : ℚ} {x : M.Blocks}

theorem mem_panel : x ∈ M.panel q i j l ↔
    x i ∈ M.fieldAt q i ∧ x j ∈ M.fieldAt q j ∧ x l = M.complete l (x i + x j) := by
  simp only [panel,Submodule.mem_inf,Submodule.mem_comap,LinearMap.mem_ker,
    LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,sub_eq_zero,and_assoc]
  rfl

theorem panel_swap (q : ℚ) (i j l : Sensor) : M.panel q j i l = M.panel q i j l := by
  ext x
  rw [M.mem_panel,M.mem_panel,add_comm (x j),and_left_comm]

variable (o : Order3 i j l)
include o

theorem panel_le (h : M.Exception q) : M.panel q i j l ≤ M.Y := by
  intro x hx
  obtain ⟨hi,hj,hl⟩ := M.mem_panel.mp hx
  have hi' := M.field_le h i hi
  have hj' := M.field_le h j hj
  rw [Y,M.mem_possible,o.sum,hl]
  constructor
  · intro t
    rcases o.cases t with rfl|rfl|rfl
    · exact hi'.1
    · exact hj'.1
    · rw [hl];exact (M.complete_mem _ _).1
  rw [← LinearMap.mem_ker,M.ker_D]
  exact M.complete_sum l (M.commonImage.add_mem hi'.2 hj'.2)

def clipPair : M.Blocks →ₗ[ℝ] M.Blocks where
  toFun x := o.put (x i) (x j) (M.complete l (x i+x j))
  map_add' x y := by
    funext t
    rcases o.cases t with rfl|rfl|rfl <;> simp [add_add_add_comm]
  map_smul' r x := by
    funext t
    rcases o.cases t with rfl|rfl|rfl <;> simp [← smul_add]

@[simp] theorem clip_i (x : M.Blocks) : M.clipPair o x i = x i := o.put₁ _ _ _
@[simp] theorem clip_j (x : M.Blocks) : M.clipPair o x j = x j := o.put₂ _ _ _
@[simp] theorem clip_l (x : M.Blocks) : M.clipPair o x l = M.complete l (x i+x j) := o.put₃ _ _ _

theorem clip_mem (hx : x ∈ M.narrow q) : M.clipPair o x ∈ M.panel q i j l := by
  rw [M.mem_panel,M.clip_i,M.clip_j,M.clip_l]
  exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩,rfl⟩

theorem clip_inj {A : M.Family} (ha : A ≤ M.N) :
    dimR (A.map (M.clipPair o)) = dimR A := by
  unfold dimR
  congr 1
  apply dim_map_eq
  intro x hx hz
  have he := ((M.mem_cancel _ x).mp (ha hx)).2
  have hi : x i = 0 := by rw [← M.clip_i o x,hz];rfl
  have hj : x j = 0 := by rw [← M.clip_j o x,hz];rfl
  rw [o.sum,hi,hj,zero_add,zero_add] at he
  funext t
  rcases o.cases t with rfl|rfl|rfl <;> assumption

theorem panel_proj (q : ℚ) : M.projS (M.panel q i j l) i = M.fieldAt q i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩;exact (M.mem_panel.mp hx).1
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,M.clip_mem o hx,M.clip_i o x⟩

end ThreeSensors.Model

end
