module

public import Rates.Products

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


theorem vanish_eq (x : M.Blocks) (i : Sensor) : x ∈ M.vanish i ↔ x i = 0 := Iff.rfl

theorem dim_projS (A : M.Family) (i : Sensor) :
    dimR (M.projS A i) + dimR (A ⊓ M.vanish i) = dimR A := dimR_map _ _

theorem eq_of_proj {A B : M.Family} (i : Sensor) (hab : A ≤ B)
    (hproj : M.projS B i ≤ M.projS A i) (hk : B ⊓ M.vanish i ≤ A) : A = B := by
  apply le_antisymm hab
  intro x hx
  obtain ⟨y,hy,he⟩ := (M.mem_projS _ _ (x i)).mp (hproj ⟨x,hx,rfl⟩)
  have hz := hk (show x - y ∈ B ⊓ M.vanish i from
    ⟨B.sub_mem hx (hab hy),by change (x-y) i = 0; rw [Pi.sub_apply,he,sub_self]⟩)
  simpa using A.add_mem hz hy

theorem projS_bot {A : M.Family} {i : Sensor} (h : A ≤ M.vanish i) :
    M.projS A i = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

def pairG (i : Sensor) (A : M.Space) := M.cancel (fun _ => A) ⊓ M.vanish i

theorem pairG_mono (i : Sensor) {A B : M.Space} (h : A ≤ B) :
    M.pairG i A ≤ M.pairG i B := inf_le_inf_right _ (M.cancel_mono fun _ => h)

theorem pairG_vanish (i : Sensor) (A : M.Space) : M.pairG i A ≤ M.vanish i := inf_le_right

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem proj_cancel (L : Sensor → M.Space) :
    M.projS (M.cancel L) i = L i ⊓ (L j ⊔ L l) := by
  ext z
  rw [M.mem_projS]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,he⟩ := (M.mem_cancel L _).mp hx
    rw [o.sum,add_assoc] at he
    refine ⟨h i,?_⟩
    rw [eq_neg_of_add_eq_zero_left he]
    exact (L j ⊔ L l).neg_mem (Submodule.mem_sup.mpr ⟨_,h j,_,h l,rfl⟩)
  · rintro ⟨ha,hbc⟩
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hbc
    refine ⟨o.put (b+c) (-b) (-c),(M.mem_cancel L _).mpr ⟨fun t => ?_,?_⟩,by simp⟩
    · rcases o.cases t with rfl|rfl|rfl <;> simp [hb,hc]
      exact ha
    · rw [o.sum]; simp

theorem mem_pairG (A : M.Space) (x : M.Blocks) :
    x ∈ M.pairG i A ↔ x i = 0 ∧ x j ∈ A ∧ x l ∈ A ∧ x j + x l = 0 := by
  rw [pairG,Submodule.mem_inf,M.vanish_eq,M.mem_cancel,o.sum]
  constructor
  · rintro ⟨⟨h,he⟩,hi⟩
    exact ⟨hi,h _,h _,by simpa [hi] using he⟩
  · rintro ⟨hi,hj,hl,he⟩
    refine ⟨⟨fun t => ?_,by simpa [hi] using he⟩,hi⟩
    rcases o.cases t with rfl|rfl|rfl <;> simp [hi,hj,hl]

theorem cancel_vanish (L : Sensor → M.Space) :
    M.cancel L ⊓ M.vanish i = M.pairG i (L j ⊓ L l) := by
  ext x
  rw [Submodule.mem_inf,M.vanish_eq,M.mem_cancel,o.sum,M.mem_pairG o]
  constructor
  · rintro ⟨⟨h,he⟩,hi⟩
    rw [hi,zero_add] at he
    refine ⟨hi,⟨h _,?_⟩,⟨?_,h _⟩,he⟩
    · rw [eq_neg_of_add_eq_zero_left he]; exact (L l).neg_mem (h l)
    · rw [eq_neg_of_add_eq_zero_right he]; exact (L j).neg_mem (h j)
  · rintro ⟨hi,hj,hl,he⟩
    refine ⟨⟨fun t => ?_,by simpa [hi] using he⟩,hi⟩
    rcases o.cases t with rfl|rfl|rfl
    · simp [hi]
    · exact hj.1
    · exact hl.2

theorem pairG_eq (A : M.Space) :
    M.pairG i A = M.cancel (o.put ⊥ A A) := by
  ext x
  rw [M.mem_pairG o,M.mem_cancel_put o,Submodule.mem_bot]
  by_cases h : x i = 0 <;> simp [h]

theorem proj_pairG (A : M.Space) : M.projS (M.pairG i A) j = A := by
  rw [M.pairG_eq o,M.proj_cancel o.rot]
  simp

theorem pairG_disj (A B : M.Space) : M.pairG i A ⊓ M.pairG j B = ⊥ := by
  apply bot_unique
  rintro x ⟨hi,hj⟩
  obtain ⟨h,_,_,he⟩ := (M.mem_pairG o A x).mp hi
  have h' : x j = 0 := hj.2
  rw [h',zero_add] at he
  change x = 0
  funext t
  rcases o.cases t with rfl|rfl|rfl <;> assumption

theorem Ki_eq : M.Ki i = M.pairG i (M.U j ⊓ M.U l) := M.cancel_vanish o M.U

theorem proj_Ki : M.projS (M.Ki i) j = M.U j ⊓ M.U l := by
  rw [M.Ki_eq o,M.proj_pairG o]

theorem proj_N : M.projS M.N i = M.Ni i := by rw [N,M.proj_cancel o,M.Ni_eq o]

theorem pairG_sub (L : Sensor → M.Space) (A : M.Space)
    (hj : A ≤ L j) (hl : A ≤ L l) : M.pairG i A ≤ M.cancel L := by
  rw [M.pairG_eq o]
  apply M.cancel_mono
  intro t
  rcases o.cases t with rfl|rfl|rfl <;> simp [hj,hl]

omit o in
theorem dim_pairG (i : Sensor) (A : M.Space) : dimR (M.pairG i A) = dimR A := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  rw [M.pairG_eq o,M.dim_cancel o]
  simp

end ThreeSensors.Model

end
