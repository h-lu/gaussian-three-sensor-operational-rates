module

public import Rates.DeleteAxis

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.CycleFactor

variable {M : Model} {q : ℚ} {r : ℕ} (C : M.CycleFactor q r)


variable (k : Fin r)

theorem private_zero (h : M.Exception q) (i : Sensor) {z} (hz : z ∈ M.S {i}) : C.proj z = 0 := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hx := (M.mem_var_read {i} x).mp hx
  fin_cases i
  · have he := C.maps_read (x:=x) (y:=0) (hx _ (by decide)) (map_zero _)
      ((hx _ (by decide)).trans (map_zero _).symm)
    rw [map_zero,map_zero,eq_comm,smul_eq_zero] at he
    exact he.resolve_left h.nonzero
  · have he := C.maps_read (x:=0) (y:=x) (map_zero _) (hx _ (by decide))
      ((map_zero _).trans (hx _ (by decide)).symm)
    rwa [map_zero,map_zero,smul_zero] at he
  have he := C.maps_read (x:=x) (y:=x) (hx _ (by decide)) (hx _ (by decide)) rfl
  have he' : ((q:ℝ)-1) • C.proj (M.F x) = 0 := by rw [sub_smul,one_smul,← he,sub_self]
  exact (smul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr h.nonunit)

theorem restore_S (h : M.Exception q) (i : Sensor) {x} (hx : x ∈ (C.residual k).S {i}) :
    C.restore k x ∈ M.S {i} := by
  obtain ⟨y,hy,rfl⟩ := hx
  change C.restore k (C.erase k (M.F y)) ∈ M.S {i}
  have hz : M.F y ∈ M.S {i} := ⟨y,hy,rfl⟩
  rw [C.restore_erase,C.component_eval,C.private_zero h i hz,Pi.zero_apply,map_zero,sub_zero]
  exact hz

theorem tau_le (h : M.Exception q) : (C.residual k).τ ≤ M.τ :=
  dim_congr (C.restore k)
    (fun _ hx => ⟨⟨C.restore_S k h _ hx.1.1,C.restore_S k h _ hx.1.2⟩,C.restore_S k h _ hx.2⟩)
    (fun _ _ he => C.restore_inj k (he.trans (map_zero _).symm))

theorem f_le : (C.residual k).fDim ≤ M.fDim :=
  dim_congr (C.restore k) (fun _ hx => ⟨C.restore_Z k hx.1,C.restore_Z k hx.2⟩)
    (fun _ _ he => C.restore_inj k (he.trans (map_zero _).symm))

theorem restore_pair (I : Finset Sensor) (hi : M.Z 1 q ≤ M.S I)
    {x} (hx : x ∈ (C.residual k).S I) : C.restore k x ∈ M.S I := by
  obtain ⟨y,hy,rfl⟩ := hx
  change C.restore k (C.erase k (M.F y)) ∈ M.S I
  rw [C.restore_erase]
  exact (M.S I).sub_mem ⟨y,hy,rfl⟩ (hi (C.axis_in k _))

theorem one_drop {P : Submodule ℝ (Vec M.s)} (hp : M.Z 1 q ≤ P) :
    finrank ℝ ↥(P ⊓ (C.component k).ker) + 1 = finrank ℝ P := by
  have hs : P.map (C.component k) = ⊤ := top_unique fun x _ =>
    ⟨_,hp (C.axis_in k x),C.section_id k x⟩
  have hh := dim_map_ker P (C.component k)
  rwa [hs,dim_top,Module.finrank_self,add_comm] at hh

theorem c_le (h : M.Exception q) : (C.residual k).cDim + 1 ≤ M.cDim := by
  have hz := M.Z_le_C one_ne_zero h.nonzero h.nonunit.symm
  unfold cDim
  rw [← C.one_drop k hz]
  apply Nat.add_le_add_right
  refine dim_congr (C.restore k) ?_ (fun _ _ he => C.restore_inj k (he.trans (map_zero _).symm))
  intro x hx
  exact ⟨⟨⟨C.restore_pair k _ (le_trans hz (le_trans inf_le_left inf_le_left)) hx.1.1,
    C.restore_pair k _ (le_trans hz (le_trans inf_le_left inf_le_right)) hx.1.2⟩,
    C.restore_pair k _ (le_trans hz inf_le_right) hx.2⟩,C.restore_zero k x⟩

theorem mu_eq (h : M.Exception q) : (C.residual k).μAt 1 q + 1 = M.μAt 1 q := by
  rw [(C.residual k).μAt_eq h.nonzero h.nonunit,h.mu,← C.one_drop k le_rfl]
  have he : ((C.residual k).Z 1 q).map (C.restore k) = M.Z 1 q ⊓ (C.component k).ker := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr
      fun _ hx => ⟨C.restore_Z k hx,C.restore_zero k _⟩) ?_
    rintro x ⟨hx,hx'⟩
    refine ⟨_,C.erase_Z k hx,?_⟩
    rw [C.restore_erase,show C.component k x = 0 from hx',map_zero,sub_zero]
  rw [← he,dim_map_eq _ _ (fun _ _ e => C.restore_inj k (e.trans (map_zero _).symm))]

theorem weak_majority (h : M.Exception q) :
    (C.residual k).cDim + (C.residual k).fDim ≤ 2 * (C.residual k).μAt 1 q := by
  have := C.c_le k h
  have := C.f_le k
  have := C.mu_eq k h
  have := h.2.2
  omega

theorem weak_other (h : M.Exception q) {t : ℝ} (ht : (q:ℝ) ≠ t) :
    2 * (C.residual k).μAt 1 t ≤ (C.residual k).cDim + (C.residual k).fDim := by
  have aux := (C.residual k).μAt_add_le (s:=1) (t:=q) (a:=1) (b:=t)
    (by simpa using sub_ne_zero.mpr ht.symm)
  have := C.weak_majority k h
  omega

theorem real_only (h : M.Exception q) : ¬ (C.residual k).irrationalMajority := by
  rintro ⟨t,ht,ht'⟩
  exact ht'.not_ge (C.weak_other k h (ht q))

theorem rest_inner (h : M.Exception q) : (C.residual k).mIn = (C.residual k).μAt 1 q := by
  have hw := C.weak_majority k h
  refine le_antisymm ((C.residual k).mIn_le ?_ ?_) ((C.residual k).rat_le_mIn q)
  · rw [(C.residual k).mOut_of_majority h.nonzero h.nonunit hw,div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hw
  intro a
  by_cases he : q = a
  · rw [← he]
  have := C.weak_other k h (t:=a) (by exact_mod_cast he)
  exact_mod_cast (show (C.residual k).μAt 1 a ≤ (C.residual k).μAt 1 q by omega)

theorem rest_total (h : M.Exception q) :
    (C.residual k).b111 (C.residual k).mIn + 2 ≤ (M.s:ℝ) + M.τ + finrank ℝ (M.Z 1 q) := by
  rw [b111,C.rest_inner k h,← h.mu]
  have hs : (C.residual k).s + 1 = M.s := C.dim_eq k
  have := C.mu_eq k h
  have := C.tau_le k h
  exact_mod_cast (show (C.residual k).s + (C.residual k).τ + (C.residual k).μAt 1 q + 2 ≤
    M.s + M.τ + M.μAt 1 q by omega)


end ThreeSensors.Model.CycleFactor

end
