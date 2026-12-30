module

public import Rates.SelectTable
public import Rates.Fits
public import Solution.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Metric Offsets
abbrev Angle := ℝ × ℝ
abbrev Master (d : ℕ) := Kind → (Coords d × Coords d)

variable {M : Model} {d e : ℕ}

def ray (ν : Kind) (a : Angle) : Angle := if ν = none then a else (1,0)

def mix {G V : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup V] [Module ℝ V]
    (t : Mode) (a : Angle) (f : G →ₗ[ℝ] V × V) : G × G →ₗ[ℝ] V :=
  let x := (LinearMap.fst _ _ _).comp f
  let y := (LinearMap.snd _ _ _).comp f
  match t with
  | .empty => 0
  | .line => (a.1 • x + a.2 • y).comp (LinearMap.fst _ _ _)
  | .plane => x.coprod y

variable (F : Family M d) (A : M.Frame e)

def standard (s : Shape) (a : Angle) : Master d →ₗ[ℝ] M.EquationSpace :=
  ∑ ν, (mix (tag s ν) (ray ν a) (F.gen ν)).comp (LinearMap.proj ν)

def project (s : Shape) (a : Angle) := A.π.comp (standard F s a)

theorem standard_apply (s : Shape) (a : Angle) (v : Master d) :
    standard F s a v = ∑ ν, mix (tag s ν) (ray ν a) (F.gen ν) (v ν) := by
  simp [standard,LinearMap.sum_apply]

theorem continuous_project (s : Shape) :
    Continuous (fun p : Angle × Master d => project F A s p.1 p.2) := by
  simp only [project,LinearMap.comp_apply,standard_apply,map_sum]
  apply continuous_finsetSum
  intro ν _
  let x := A.π.comp ((LinearMap.fst _ _ _).comp (F.gen ν))
  let y := A.π.comp ((LinearMap.snd _ _ _).comp (F.gen ν))
  have hp : Continuous (fun p : Angle × Master d => p.2 ν) :=
    (continuous_apply ν).comp continuous_snd
  have hx := x.continuous_of_finiteDimensional.comp hp.fst
  have hy := y.continuous_of_finiteDimensional.comp hp.fst
  have hz := y.continuous_of_finiteDimensional.comp hp.snd
  have ha : Continuous (fun p : Angle × Master d => ray ν p.1) := by
    unfold ray
    by_cases h : ν = none
    · simp only [h,↓reduceIte];exact continuous_fst
    · simp only [h,↓reduceIte];exact continuous_const
  cases tag s ν with
  | empty => simp only [mix,LinearMap.zero_apply,map_zero];exact continuous_const
  | line =>
    simp only [mix,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    exact (ha.fst.smul hx).add (ha.snd.smul hy)
  | plane =>
    simp only [mix,LinearMap.coprod_apply,map_add]
    exact hx.add hz

theorem mix_le (s : Shape) (a : Angle) (ν : Kind) (v : Coords d × Coords d) :
    mix (tag s ν) (ray ν a) (F.gen ν) v ∈ (standard F s a).range := by
  refine ⟨Pi.single ν v,?_⟩
  rw [standard_apply,Finset.sum_eq_single ν,Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,map_zero]
  · simp

theorem group_le (s : Shape) (a : Angle) : M.group s.1 ≤ (standard F s a).range := by
  apply iSup₂_le
  intro S hS x hx
  have hp : (x,0) ∈ (F.gen (some S)).range := by rw [F.range]; exact ⟨hx,zero_mem _⟩
  obtain ⟨v,hv⟩ := hp
  simpa [mix,tag,ray,hS,hv] using mix_le F s a (some S) (v,0)

theorem angle_dir {a : Angle} (ha : a ∈ sphere 0 1) :
    ∃ (ξ : Dir) (k : ℝ), k ≠ 0 ∧ a.1 = k * ξ.fst ∧ a.2 = k * ξ.snd := by
  rw [mem_sphere,dist_zero_right] at ha
  by_cases h : a.1 = 0
  · refine ⟨.vert,a.2,fun h' => ?_,by simp [h],by simp⟩
    have hz : a = 0 := Prod.ext h h'
    simp [hz] at ha
  exact ⟨.affine (a.2/a.1),a.1,h,by simp,by simp [mul_div_cancel₀ _ h]⟩

theorem line_le (J : Finset Block) {a : Angle} (ha : a ∈ sphere 0 1) :
    ∃ ξ : Dir, M.E ξ ≤ (standard F (J,.line) a).range := by
  obtain ⟨ξ,k,hk,h₁,h₂⟩ := angle_dir ha
  refine ⟨ξ,?_⟩
  rintro _ ⟨p,rfl⟩
  have hp : p.val ∈ (F.gen none).range := by rw [F.range];exact p.property
  obtain ⟨v,hv⟩ := hp
  apply ((standard F (J,.line) a).range.smul_mem_iff hk).mp
  simpa [tag,ray,mix,hv,h₁,h₂,Model.evalDir_apply,smul_add,mul_smul] using
    mix_le F (J,.line) a none (v,0)

theorem plane_le (J : Finset Block) (a : Angle) :
    M.Nplus ≤ (standard F (J,.plane) a).range := by
  rw [← M.E_sup (show Dir.affine 0 ≠ Dir.vert by simp)]
  refine sup_le ?_ ?_
  · rintro _ ⟨p,rfl⟩
    have hp : p.val ∈ (F.gen none).range := by rw [F.range];exact p.property
    obtain ⟨v,hv⟩ := hp
    simpa [tag,mix,hv,Model.evalDir_apply] using mix_le F (J,.plane) a none (v,0)
  · rintro _ ⟨p,rfl⟩
    have hp : p.val ∈ (F.gen none).range := by rw [F.range];exact p.property
    obtain ⟨v,hv⟩ := hp
    simpa [tag,mix,hv,Model.evalDir_apply] using mix_le F (J,.plane) a none (0,v)

open Model
variable {z : Block → ℝ} {u : ℝ}

theorem rank_project (hf : M.Fits Set.univ z u) (s : Shape) {a : Angle}
    (ha : a ∈ sphere 0 1) :
    levels (weight z u) s ≤ finrank ℝ (project F A s a).range := by
  rw [levels,Nat.ceil_le,project,LinearMap.range_comp,rank_on_eq (A.ker.trans M.ker_D.symm),
    power_eq]
  change _ ≤ M.rd (standard F s a).range
  obtain ⟨J,t⟩ := s
  obtain ⟨h₀,h₁,h₂⟩ := le_br_iff.mp (hf.test J)
  cases t with
  | empty =>
    simp only [Mode.rk,Nat.cast_zero,mul_zero,zero_add]
    exact h₀.trans (M.rd_mono (group_le F (J,.empty) a))
  | line =>
    obtain ⟨ξ,hξ⟩ := line_le F J ha
    simp only [Mode.rk,Nat.cast_one,mul_one]
    rw [add_comm]
    exact (h₁ ξ (Set.mem_univ _)).trans (M.rd_mono (sup_le (group_le F (J,.line) a) hξ))
  | plane =>
    simp only [Mode.rk,Nat.cast_ofNat]
    rw [mul_comm,add_comm]
    exact h₂.trans (M.rd_mono (sup_le (group_le F (J,.plane) a) (plane_le F J a)))

include F A in
theorem levels_le (hf : M.Fits Set.univ z u) (s : Shape) :
    levels (weight z u) s ≤ e := by
  have h : ((1,0):Angle) ∈ sphere 0 1 := by simp [Prod.norm_def]
  exact (rank_project F A hf s h).trans
    ((Submodule.finrank_le _).trans_eq (finrank_coords e))

theorem standard_room (hf : M.Fits Set.univ z u) (s : Shape) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ sphere (0:Angle) 1,
      Room (project F A s a) (levels (weight z u) s) C :=
  room_uniform (continuous_project F A s) (isCompact_sphere _ _)
    (fun _ ha => rank_project F A hf s ha)


end ThreeSensors.Arrays

end
