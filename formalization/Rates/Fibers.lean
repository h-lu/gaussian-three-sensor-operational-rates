module

public import Rates.Defs
public import Solution.Graph
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

theorem mem_var_read (I : Finset Sensor) (x : M.X) :
    x ∈ M.variations I ↔ ∀ i ∉ I, M.reading i x = 0 :=
  M.mem_variations_iff I x

theorem mem_var_pair (p : Equiv.Perm Sensor) (x : M.X) (i j l : Sensor)
    (h : i ≠ j) (h' : i ≠ l) (h'' : j ≠ l) :
    x ∈ M.variations {p j, p l} ↔ M.reading (p i) x = 0 := by
  rw [mem_var_read]
  constructor
  · exact fun he => he _ (by simp [h,h'])
  · intro he t ht
    obtain ⟨a,rfl⟩ := p.surjective t
    simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq,
      not_or] at ht
    have hex : ∀ i j l a : Sensor, i ≠ j → i ≠ l → j ≠ l → a ≠ j ∧ a ≠ l → a = i := by decide
    have : a = i := hex i j l a h h' h'' ht
    rwa [this]

theorem S_pair (i j l : Sensor) (h : i ≠ j) (h' : i ≠ l) (h'' : j ≠ l) :
    M.S {j,l} = (M.reading i).ker.map M.F := by
  unfold S
  congr 1
  exact Submodule.ext fun x => (M.mem_var_pair 1 x i j l h h' h'').trans
    (LinearMap.mem_ker.symm)

theorem C_eq :
    M.C = ((M.reading 2).ker.map M.F ⊓ (M.reading 1).ker.map M.F) ⊓
      (M.reading 0).ker.map M.F := by
  rw [C, M.S_pair 2 0 1 (by decide) (by decide) (by decide),
    M.S_pair 1 0 2 (by decide) (by decide) (by decide),
    M.S_pair 0 1 2 (by decide) (by decide) (by decide)]

theorem mem_K (p : Equiv.Perm Sensor) (u v : Vec M.s) :
    (u,v) ∈ M.K p ↔ ∃ x y : M.X, M.reading (p 1) x = 0 ∧ M.reading (p 0) y = 0 ∧
      M.reading (p 2) x = M.reading (p 2) y ∧ M.F x = u ∧ M.F y = v := by
  simp only [K, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_prod,
    M.mem_var_pair p _ 1 0 2 (by decide) (by decide) (by decide),
    M.mem_var_pair p _ 0 1 2 (by decide) (by decide) (by decide), LinearMap.mem_ker,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    map_sub, sub_eq_zero, LinearMap.prodMap_apply, Prod.mk.injEq, Prod.exists, and_assoc]

theorem mem_orderZ (p : Equiv.Perm Sensor) (a b : ℝ) (z : Vec M.s) :
    z ∈ M.orderZ p a b ↔ (a • z,b • z) ∈ M.K p := by
  rfl

theorem mem_Z (a b : ℝ) (z : Vec M.s) :
    z ∈ M.Z a b ↔ (a • z,b • z) ∈ M.K 1 := Iff.rfl

theorem mem_Z_one (b : ℝ) (z : Vec M.s) :
    z ∈ M.Z 1 b ↔ (z,b • z) ∈ M.K 1 := by rw [M.mem_Z, one_smul]

theorem mem_J (z : Vec M.s) :
    z ∈ M.J ↔ (z,0) ∈ M.K 1 ∧ (0,z) ∈ M.K 1 := by
  simp [J, M.mem_Z]

theorem components_K {u v : Vec M.s} (h : (u,v) ∈ M.K 1) :
    u ∈ M.S {0,2} ∧ v ∈ M.S {1,2} ∧ u-v ∈ M.S {0,1} := by
  obtain ⟨x,y,hx,hy,hxy,rfl,rfl⟩ := (M.mem_K 1 u v).mp h
  rw [M.S_pair 2 0 1 (by decide) (by decide) (by decide),
    M.S_pair 1 0 2 (by decide) (by decide) (by decide),
    M.S_pair 0 1 2 (by decide) (by decide) (by decide)]
  refine ⟨⟨x,hx,rfl⟩, ⟨y,hy,rfl⟩, x-y, ?_, map_sub _ _ _⟩
  change M.reading 2 (x-y) = 0
  rw [map_sub, sub_eq_zero]
  exact hxy

theorem J_le_C : M.J ≤ M.C := by
  intro z hz
  obtain ⟨hu,hv⟩ := (M.mem_J z).mp hz
  have a := M.components_K hu
  have b := M.components_K hv
  exact ⟨⟨by simpa using a.2.2, a.1⟩, b.2.1⟩

theorem J_le_Z (s t : ℝ) : M.J ≤ M.Z s t := by
  intro z hz
  obtain ⟨hu,hv⟩ := (M.mem_J z).mp hz
  rw [mem_Z]
  simpa using (M.K 1).add_mem ((M.K 1).smul_mem s hu) ((M.K 1).smul_mem t hv)

theorem Z_le_C {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hne : s ≠ t) : M.Z s t ≤ M.C := by
  intro z hz
  obtain ⟨a,b,c⟩ := M.components_K ((M.mem_Z _ _ z).mp hz)
  rw [← sub_smul] at c
  exact ⟨⟨((M.S _).smul_mem_iff (sub_ne_zero.mpr hne)).mp c, ((M.S _).smul_mem_iff hs).mp a⟩,
    ((M.S _).smul_mem_iff ht).mp b⟩

theorem μAt_eq {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    M.μAt 1 t = finrank ℝ (M.Z 1 t) := by
  rw [μAt, inf_eq_right.mpr (M.Z_le_C one_ne_zero h0 h1.symm)]

theorem Z_inf_eq_J {s t a b : ℝ} (hne : s*b - t*a ≠ 0) :
    M.Z s t ⊓ M.Z a b = M.J := by
  refine le_antisymm ?_ (le_inf (M.J_le_Z _ _) (M.J_le_Z _ _))
  rintro z ⟨hz,hw⟩
  change z ∈ M.Z s t at hz
  change z ∈ M.Z a b at hw
  rw [mem_Z] at hz hw
  rw [mem_J]
  constructor
  · rw [← (M.K 1).smul_mem_iff hne]
    convert (M.K 1).sub_mem ((M.K 1).smul_mem b hz) ((M.K 1).smul_mem t hw) using 1
    ext <;> simp <;> ring
  · rw [← (M.K 1).smul_mem_iff hne]
    convert (M.K 1).sub_mem ((M.K 1).smul_mem s hw) ((M.K 1).smul_mem a hz) using 1
    ext <;> simp <;> ring

theorem μAt_add_le {s t a b : ℝ} (hne : s*b - t*a ≠ 0) :
    M.μAt s t + M.μAt a b ≤ M.cDim + M.fDim := by
  unfold μAt cDim fDim
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  apply Nat.add_le_add (Submodule.finrank_mono (sup_le inf_le_left inf_le_left))
  apply Submodule.finrank_mono
  rw [← M.Z_inf_eq_J hne]
  exact inf_le_inf inf_le_right inf_le_right

theorem μAt_le_c (s t : ℝ) : M.μAt s t ≤ M.cDim :=
  Submodule.finrank_mono inf_le_left

theorem f_le_μAt (s t : ℝ) : M.fDim ≤ M.μAt s t :=
  Submodule.finrank_mono (le_inf M.J_le_C (M.J_le_Z s t))

end ThreeSensors.Model

end
