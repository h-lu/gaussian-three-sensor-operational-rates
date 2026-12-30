module

public import Rates.TargetGraph

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

/-- One representative of every real projective direction. -/
inductive Dir where
  | affine (a : ℝ)
  | vert

namespace Dir

def fst : Dir → ℝ | affine _ => 1 | vert => 0
def snd : Dir → ℝ | affine a => a | vert => 1

@[simp] theorem fst_affine (a : ℝ) : (affine a).fst = 1 := rfl
@[simp] theorem snd_affine (a : ℝ) : (affine a).snd = a := rfl
@[simp] theorem fst_vert : vert.fst = 0 := rfl
@[simp] theorem snd_vert : vert.snd = 1 := rfl

def axis (i : Sensor) : Dir :=
  if i = 0 then affine 0 else if i = 1 then vert else affine 1

@[simp] theorem axis0 : axis 0 = affine 0 := rfl
@[simp] theorem axis1 : axis 1 = vert := rfl
@[simp] theorem axis2 : axis 2 = affine 1 := rfl

theorem det {a b : Dir} (h : a ≠ b) : a.fst * b.snd - a.snd * b.fst ≠ 0 := by
  cases a <;> cases b <;> simp_all [sub_ne_zero,ne_comm]

def rational : Set Dir := {x | x = vert ∨ ∃ q : ℚ, x = affine q}
def axes : Set Dir := Set.range axis

theorem axes_rat : axes ⊆ rational := by
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact .inr ⟨0,by simp⟩
  · exact .inl rfl
  · exact .inr ⟨1,by simp⟩

end Dir

namespace Model
variable (M : Model)

/-- Real pencil before applying the target quotient D. -/
def evalDir (ξ : Dir) : M.stars →ₗ[ℝ] M.EquationSpace :=
  LinearMap.comp (ξ.fst • LinearMap.fst ℝ M.EquationSpace M.EquationSpace +
    ξ.snd • LinearMap.snd ℝ M.EquationSpace M.EquationSpace) M.stars.subtype

def E (ξ : Dir) : M.Space := (M.evalDir ξ).range

theorem evalDir_apply (ξ : Dir) (p : M.stars) :
    M.evalDir ξ p = ξ.fst • p.val.1 + ξ.snd • p.val.2 := rfl

theorem mem_E (ξ : Dir) (z : M.EquationSpace) :
    z ∈ M.E ξ ↔ ∃ x ∈ M.U 0, ∃ y ∈ M.U 1, x+y ∈ M.U 2 ∧
      ξ.fst • x + ξ.snd • y = z := by
  constructor
  · rintro ⟨⟨⟨x,y⟩,hx,hy,hz⟩,rfl⟩
    exact ⟨x,hx,y,hy,hz,rfl⟩
  · rintro ⟨x,hx,y,hy,hz,rfl⟩
    exact ⟨⟨(x,y),hx,hy,hz⟩,rfl⟩

theorem stars_Ni (p : M.stars) :
    p.val.1 ∈ M.Ni 0 ∧ p.val.2 ∈ M.Ni 1 ∧ p.val.1+p.val.2 ∈ M.Ni 2 := by
  rw [M.Ni_eq Order3.base,M.Ni_eq Order3.base.swap,M.Ni_eq Order3.base.rot']
  obtain ⟨⟨x,y⟩,hx,hy,hz⟩ := p
  exact ⟨⟨hx,Submodule.mem_sup.mpr ⟨-y,neg_mem hy,_,hz,by change -y+(x+y)=x;abel⟩⟩,
    ⟨hy,Submodule.mem_sup.mpr ⟨-x,neg_mem hx,_,hz,by change -x+(x+y)=y;abel⟩⟩,
    ⟨hz,Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩⟩⟩

theorem E_le (ξ : Dir) : M.E ξ ≤ M.Nplus := by
  rintro _ ⟨p,rfl⟩
  obtain ⟨a,b,_⟩ := M.stars_Ni p
  exact M.Nplus.add_mem (M.Nplus.smul_mem _ a.2) (M.Nplus.smul_mem _ b.2)

theorem E_axis (i : Sensor) : M.E (.axis i) = M.Ni i := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    obtain ⟨a,b,c⟩ := M.stars_Ni p
    rw [M.evalDir_apply]
    fin_cases i
    · simpa using a
    · simpa using b
    · simpa using c
  · intro x hx
    rw [M.mem_E]
    fin_cases i
    · change x ∈ M.Ni 0 at hx
      rw [M.Ni_eq Order3.base] at hx
      obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hx.2
      exact ⟨x,hx.1,-b,neg_mem hb,by rw [← he];simpa [add_assoc,add_comm,add_left_comm] using hc,
        by simp⟩
    · change x ∈ M.Ni 1 at hx
      rw [M.Ni_eq Order3.base.swap] at hx
      obtain ⟨a,ha,c,hc,he⟩ := Submodule.mem_sup.mp hx.2
      exact ⟨-a,neg_mem ha,x,hx.1,by rw [← he,neg_add_cancel_left];exact hc,by simp⟩
    · change x ∈ M.Ni 2 at hx
      rw [M.Ni_eq Order3.base.rot'] at hx
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hx.2
      exact ⟨a,ha,b,hb,by rw [he];exact hx.1,by simpa using he⟩

theorem E_sup {a b : Dir} (hab : a ≠ b) : M.E a ⊔ M.E b = M.Nplus := by
  apply le_antisymm (sup_le (M.E_le a) (M.E_le b))
  rw [← M.sup_Ni Order3.base,← M.E_axis,← M.E_axis]
  have he (ξ : Dir) : M.E ξ ≤ M.E a ⊔ M.E b := by
    rintro _ ⟨p,rfl⟩
    apply ((M.E a ⊔ M.E b).smul_mem_iff (Dir.det hab)).mp
    have ha : M.evalDir a p ∈ M.E a := ⟨_,rfl⟩
    have hb : M.evalDir b p ∈ M.E b := ⟨_,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨_, (M.E a).smul_mem (ξ.fst*b.snd - ξ.snd*b.fst) ha,
      _, (M.E b).smul_mem (a.fst*ξ.snd-a.snd*ξ.fst) hb, ?_⟩
    simp only [M.evalDir_apply]
    module
  exact sup_le (he _) (he _)

theorem mixed_slope (q : ℚ) : M.mixed (slope q) = M.E (.affine q) := by
  rw [slope, M.mixed_line,E]
  congr 1
  apply LinearMap.ext
  intro p
  simp [pencil_apply,evalDir_apply]

theorem mixed_vert : M.mixed vertical = M.E .vert := by
  rw [vertical, M.mixed_line,E]
  congr 1
  apply LinearMap.ext
  intro p
  simp [pencil_apply,evalDir_apply]

theorem mixed_full : M.mixed ⊤ = M.Nplus := by
  refine le_antisymm ((M.mixed_le_iff _ _).mpr ?_) ?_
  · rintro q _ _ ⟨p,rfl⟩
    obtain ⟨a,b,_⟩ := M.stars_Ni p
    exact M.Nplus.add_mem (M.Nplus.smul_mem _ a.2) (M.Nplus.smul_mem _ b.2)
  · rw [← M.E_sup (show Dir.affine (0:ℝ) ≠ Dir.vert by simp),← M.mixed_vert,
      ← Rat.cast_zero (α:=ℝ), ← M.mixed_slope]
    exact sup_le (M.mixed_mono le_top) (M.mixed_mono le_top)
end Model

end ThreeSensors

end
