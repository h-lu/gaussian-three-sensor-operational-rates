module

public import Rates.Products
public import Rates.Reconstruct

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


theorem section_blocks :
    ∃ r : M.Blocks →ₗ[ℝ] M.X,
      (∀ x ∈ M.Y, ∀ i, M.localA i (M.reading i (r x)) = x i) ∧
      ∀ x ∈ M.Y, ∀ i, x i = 0 → M.reading i (r x) = 0 := by
  choose p _ hp using fun i => lift_on (M.localA i) ⊤
  let f : M.Blocks →ₗ[ℝ] Readings M.m := LinearMap.piMap p
  have ha (x) (hx : x ∈ M.Y) (i : Sensor) : M.localA i (f x i) = x i := by
    apply hp
    rw [Submodule.map_top]
    exact (M.mem_rect _ _).mp hx.1 i
  have hv (x : M.Y) : f x ∈ M.X := by
    rw [← M.D_A_eq_zero_iff,← M.sum_localA,Finset.sum_congr rfl (fun i _ => ha x x.property i)]
    exact ((M.mem_possible _ _).mp x.property).2
  obtain ⟨r,hr⟩ := ((f.domRestrict M.Y).codRestrict M.X hv).exists_extend
  have he (x) (hx : x ∈ M.Y) : (r x).val = f x :=
    congrArg Subtype.val (DFunLike.congr_fun hr (⟨x,hx⟩ : M.Y))
  refine ⟨r,fun x hx i => ?_,fun x hx i hi => ?_⟩
  · change M.localA i ((r x).val i) = x i
    rw [he x hx,ha x hx]
  · change (r x).val i = 0
    rw [he x hx]
    change p i (x i) = 0
    rw [hi,map_zero]

def rise := M.section_blocks.choose
def foot (A : M.Family) := A.map M.rise

theorem rise_local {x : M.Blocks} (hx : x ∈ M.Y) (i : Sensor) :
    M.localA i (M.reading i (M.rise x)) = x i := M.section_blocks.choose_spec.1 x hx i

theorem rise_zero {x : M.Blocks} (hx : x ∈ M.Y) {i : Sensor} (hi : x i = 0) :
    M.reading i (M.rise x) = 0 := M.section_blocks.choose_spec.2 x hx i hi

theorem rise_total {x : M.Blocks} (hx : x ∈ M.Y) :
    M.B (M.F (M.rise x)) = M.total x := by
  rw [M.total_eq,← M.A_val,← M.sum_localA]
  exact Finset.sum_congr rfl fun i _ => M.rise_local hx i

theorem rise_N {x : M.Blocks} (hx : x ∈ M.Y) :
    M.F (M.rise x) = 0 ↔ x ∈ M.N := by
  rw [← M.injective_B.eq_iff,M.rise_total hx,map_zero]
  exact ⟨fun e => ⟨hx.1,e⟩,fun h => h.2⟩

theorem dim_foot {A : M.Family} (h : A ≤ M.Y) : dimR (M.foot A) = dimR A := by
  unfold dimR foot
  congr 1
  apply dim_map_eq
  intro x hx he
  funext i
  rw [← M.rise_local (h hx) i,he,map_zero,map_zero]
  rfl

theorem foot_sub {A B : M.Family} (h : A ≤ B) : M.foot A ≤ M.foot B :=
  Submodule.map_mono h

theorem foot_ker {A : M.Family} (ha : A ≤ M.Y) :
    M.foot A ⊓ M.F.ker = M.foot (A ⊓ M.N) := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hz⟩
    exact ⟨y,⟨hy,(M.rise_N (ha hy)).mp hz⟩,rfl⟩
  · rintro ⟨y,⟨hy,hn⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(M.rise_N (ha hy)).mpr hn⟩

theorem foot_proj {A B : M.Family} {i : Sensor} (ha : A ≤ M.Y) (hb : B ≤ M.Y)
    (hs : M.projS A i ≤ M.projS B i) :
    M.foot A ≤ M.foot B ⊔ (M.reading i).ker := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := (M.mem_projS B i (x i)).mp (hs ⟨x,hx,rfl⟩)
  refine Submodule.mem_sup.mpr ⟨M.rise y,⟨y,hy,rfl⟩,M.rise (x-y),?_,by
    rw [map_sub,add_sub_cancel]⟩
  exact M.rise_zero (M.Y.sub_mem (ha hx) (hb hy)) (by rw [Pi.sub_apply,he,sub_self])

theorem foot_vanish {A : M.Family} {i : Sensor} (ha : A ≤ M.Y) :
    M.foot (A ⊓ M.vanish i) ≤ (M.reading i).ker := by
  rintro _ ⟨x,⟨hx,hi⟩,rfl⟩
  exact M.rise_zero (ha hx) hi

end ThreeSensors.Model

end
