module

public import Rates.RowRank
public import Solution.Factor

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

namespace Order3
variable {i j l : Sensor} (o : Order3 i j l) {α : Type}

include o
def put (_o : Order3 i j l) (a b c : α) : Sensor → α :=
  fun t => if t = i then a else if t = j then b else c

@[simp] theorem put₁ (a b c : α) : o.put a b c i = a := by simp [put]
@[simp] theorem put₂ (a b c : α) : o.put a b c j = b := by simp [put,o.ij.symm]
@[simp] theorem put₃ (a b c : α) : o.put a b c l = c := by simp [put,o.il.symm,o.jl.symm]

theorem put_eq (f : Sensor → α) : o.put (f i) (f j) (f l) = f := by
  funext t
  rcases o.cases t with rfl|rfl|rfl <;> simp
end Order3

namespace Model
variable (M : Model)

abbrev Blocks := Sensor → M.EquationSpace
abbrev Family := Submodule ℝ M.Blocks

def total : M.Blocks →ₗ[ℝ] M.EquationSpace := ∑ i, LinearMap.proj i
def slice (i : Sensor) : M.Blocks →ₗ[ℝ] M.EquationSpace := LinearMap.proj i
def vanish (i : Sensor) : M.Family := (M.slice i).ker

def rect (L : Sensor → M.Space) : M.Family := Submodule.pi Set.univ L
def possible (L : Sensor → M.Space) : M.Family := M.rect L ⊓ (M.D.comp M.total).ker
def cancel (L : Sensor → M.Space) : M.Family := M.rect L ⊓ M.total.ker
def Y := M.possible M.U
def N := M.cancel M.U
def KH := M.cancel M.Hi
def Ki (i : Sensor) := M.N ⊓ M.vanish i
def projS (G : M.Family) (i : Sensor) : M.Space := G.map (M.slice i)

theorem total_eq (x : M.Blocks) : M.total x = ∑ i, x i := by
  simp [total,LinearMap.sum_apply]

theorem mem_rect (L : Sensor → M.Space) (x : M.Blocks) :
    x ∈ M.rect L ↔ ∀ i, x i ∈ L i := by simp [rect,Submodule.mem_pi]

theorem mem_cancel (L : Sensor → M.Space) (x : M.Blocks) :
    x ∈ M.cancel L ↔ (∀ i, x i ∈ L i) ∧ ∑ i, x i = 0 := by
  rw [cancel,Submodule.mem_inf,M.mem_rect,LinearMap.mem_ker,M.total_eq]

theorem mem_possible (L : Sensor → M.Space) (x : M.Blocks) :
    x ∈ M.possible L ↔ (∀ i, x i ∈ L i) ∧ M.D (∑ i, x i) = 0 := by
  rw [possible,Submodule.mem_inf,M.mem_rect,LinearMap.mem_ker,LinearMap.comp_apply,M.total_eq]

theorem mem_projS (G : M.Family) (i : Sensor) (z : M.EquationSpace) :
    z ∈ M.projS G i ↔ ∃ x ∈ G, x i = z := Iff.rfl

theorem projS_mono {G H : M.Family} (h : G ≤ H) (i : Sensor) :
    M.projS G i ≤ M.projS H i := Submodule.map_mono h

theorem projS_le (L : Sensor → M.Space) (i : Sensor) :
    M.projS (M.possible L) i ≤ L i := by
  rintro _ ⟨x,hx,rfl⟩
  exact ((M.mem_rect L x).mp hx.1) i

theorem cancel_le (L : Sensor → M.Space) : M.cancel L ≤ M.possible L :=
  inf_le_inf_left _ (M.total.ker_le_ker_comp M.D)

theorem N_le : M.N ≤ M.Y := M.cancel_le _

theorem rect_mono {L R : Sensor → M.Space} (h : L ≤ R) : M.rect L ≤ M.rect R :=
  fun x hx => (M.mem_rect _ _).mpr fun i => h i ((M.mem_rect _ x).mp hx i)

theorem possible_mono {L R : Sensor → M.Space} (h : L ≤ R) :
    M.possible L ≤ M.possible R := inf_le_inf_right _ (M.rect_mono h)

theorem cancel_mono {L R : Sensor → M.Space} (h : L ≤ R) :
    M.cancel L ≤ M.cancel R := inf_le_inf_right _ (M.rect_mono h)

theorem KH_le : M.KH ≤ M.N := M.cancel_mono fun _ => inf_le_left

theorem Ki_le (i : Sensor) : M.Ki i ≤ M.N := inf_le_left

theorem possible_inf_N {L : Sensor → M.Space} (h : L ≤ M.U) :
    M.possible L ⊓ M.N = M.cancel L := by
  refine le_antisymm (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans inf_le_right)) (le_inf (M.cancel_le L) (M.cancel_mono h))

theorem dim_rect (L : Sensor → M.Space) : dimR (M.rect L) = ∑ i, dimR (L i) := by
  let f := LinearMap.piMap fun i => (L i).subtype
  have hi : Function.Injective f := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  have he : f.range = M.rect L := by
    ext x
    rw [M.mem_rect]
    exact ⟨by rintro ⟨y,rfl⟩; exact fun i => (y i).property,
      fun h => ⟨fun i => ⟨x i,h i⟩,rfl⟩⟩
  rw [← he]
  simp only [dimR,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype,Nat.cast_sum]

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem put_le {A B C : M.Space} (ha : A ≤ M.U i) (hb : B ≤ M.U j) (hc : C ≤ M.U l) :
    o.put A B C ≤ M.U := by
  intro t
  rcases o.cases t with rfl|rfl|rfl <;> simp [ha,hb,hc]

theorem mem_cancel_put (A B C : M.Space) (x : M.Blocks) :
    x ∈ M.cancel (o.put A B C) ↔ x i ∈ A ∧ x j ∈ B ∧ x l ∈ C ∧ x i + x j + x l = 0 := by
  rw [M.mem_cancel,o.sum]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨by simpa using h i,by simpa using h j,by simpa using h l,e⟩
  · rintro ⟨ha,hb,hc,e⟩
    refine ⟨fun t => ?_,e⟩
    rcases o.cases t with rfl|rfl|rfl <;> simp [ha,hb,hc]

theorem total_rect (L : Sensor → M.Space) :
    (M.rect L).map M.total = L i ⊔ L j ⊔ L l := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [M.total_eq,o.sum]
    have h := (M.mem_rect L _).mp hx
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,h i,_,h j,rfl⟩,_,h l,rfl⟩
  · intro hz
    obtain ⟨v,hv,c,hc,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨o.put a b c,(M.mem_rect _ _).mpr fun t => ?_,by simp [M.total_eq,o.sum]⟩
    rcases o.cases t with rfl|rfl|rfl <;> simp [ha,hb,hc]

theorem dim_possible (L : Sensor → M.Space) :
    dimR (M.possible L) = dimR (L i) + dimR (L j) + dimR (L l) - M.rd (L i ⊔ L j ⊔ L l) := by
  have h := dimR_map (M.D.comp M.total) (M.rect L)
  rw [Submodule.map_comp,M.total_rect o,M.dim_rect,o.sum] at h
  exact eq_sub_of_add_eq' h

theorem dim_cancel (L : Sensor → M.Space) :
    dimR (M.cancel L) = dimR (L i) + dimR (L j) + dimR (L l) - dimR (L i ⊔ L j ⊔ L l) := by
  have h := dimR_map M.total (M.rect L)
  rw [M.total_rect o,M.dim_rect,o.sum] at h
  exact eq_sub_of_add_eq' h

omit o in
theorem dim_N (hm : M.Valid) : dimR M.N = M.d := by
  rw [N,M.dim_cancel Order3.base, M.sumU_top hm.2.2.2.2.2 Order3.base,M.dimR_top,d,Order3.base.sum,n,n,n]
  ring

end ThreeSensors.Model

end
