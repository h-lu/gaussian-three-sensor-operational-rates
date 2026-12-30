module

public import Rates.Chosen

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

theorem Model.J_le_difference (M : Model) (q : ℚ) : M.J ≤ M.differenceSpace q := by
  intro z hz
  refine ⟨(0,z), ((M.mem_J _).mp hz).2, ?_⟩
  change z - (q:ℝ) • (0 : Vec M.s) = z
  simp

theorem Model.gap_of_pure (M : Model) {h : ℕ} {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1)
    (hc : M.cDim = h) (hm : M.C ≤ M.Z 1 q) (hj : Disjoint M.C (M.differenceSpace q)) :
    M.gap = h ∧ (1 ≤ h → M.Exception q) := by
  have hf : M.fDim = 0 := Submodule.finrank_eq_zero.mpr
    (eq_bot_iff.mpr ((le_inf M.J_le_C (M.J_le_difference q)).trans hj.le_bot))
  have hμ : M.μAt 1 q = h := by rw [μAt,inf_eq_left.mpr hm]; exact hc
  have he (hp : 1 ≤ h) : M.Exception q := ⟨h0,h1,by omega⟩
  refine ⟨?_,he⟩
  by_cases hp : 1 ≤ h
  · rw [(he hp).gap_formula, show 2 * M.μAt 1 q - (M.cDim + M.fDim) = h by omega]
  have hn : ¬ ∃ r, M.Exception r := by
    rintro ⟨r,_,_,hr⟩
    have := M.μAt_le_c 1 r
    omega
  rw [M.gap_eq_zero.mpr hn,show h = 0 by omega,Nat.cast_zero]

namespace Observations

variable (O : Observations)

theorem attain_chosen {k : ℕ} (F : O.X →ₗ[ℝ] Vec k) (hf : Function.Surjective F)
    {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1) {P : Submodule ℝ (O.X × O.X)}
    (hP : P ≤ O.lifts) (hk : P.map (O.delta q) ≤ F.ker)
    (he : (O.R 0 ⊔ F.ker) ⊓ (O.R 1 ⊔ F.ker) ⊓ (O.R 2 ⊔ F.ker) =
      P.map O.fstMap ⊔ F.ker)
    (hd : Disjoint (P.map O.fstMap) (O.Dq q ⊔ F.ker)) {h : ℕ}
    (hh : finrank ℝ (P.map O.fstMap) = h) :
    (O.model F).gap = h ∧ (1 ≤ h → (O.model F).Exception q) := by
  let E := P.map O.fstMap
  have hc : (O.model F).C = E.map F := by
    refine (O.model_C F).trans ?_
    apply Submodule.comap_injective_of_surjective hf
    rw [Submodule.comap_inf,Submodule.comap_inf,Submodule.comap_map_eq,
      Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.comap_map_eq]
    rw [inf_comm,← inf_assoc,inf_right_comm]
    exact he
  have hdis : Disjoint (E.map F) ((O.Dq q).map F) := by
    rw [disjoint_iff,Submodule.map_inf_eq_map_inf_comap,Submodule.comap_map_eq,hd.eq_bot,
      Submodule.map_bot]
  apply Model.gap_of_pure _ h0 h1
  · have hdim := dim_map_eq E F (fun x hx hx0 =>
      Submodule.disjoint_def.mp hd x hx (Submodule.mem_sup_right hx0))
    exact (congrArg (fun A : Submodule ℝ (Vec k) => finrank ℝ A) hc).trans (hdim.trans hh)
  · refine hc.le.trans ?_
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    have hp' : F (p.2 - (q:ℝ) • p.1) = 0 := hk ⟨p,hp,rfl⟩
    rw [map_sub,map_smul,sub_eq_zero] at hp'
    exact (O.mem_model_Z F q _).mpr ⟨p.1,p.2,hP hp,rfl,hp'⟩
  · exact hdis.mono hc.le (O.model_dif F q).le

theorem attain {k h : ℕ} (hk : k ≤ O.n) (hh : h ≤ min O.cycles (min k (O.n - k)))
    (q : ℚ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    ∃ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F ∧ (O.model F).gap = h ∧
      (1 ≤ h → (O.model F).Exception q) := by
  have hz : (q:ℝ) ≠ 0 := by exact_mod_cast h0
  have ho : (q:ℝ) ≠ 1 := by exact_mod_cast h1
  obtain ⟨P,hP,hd,he,hE⟩ := O.choose_lifts hz ho (h:=h) (by omega)
  have hx : P.map (O.delta q) ≤ O.Dq q := Submodule.map_mono hP
  have hd' : Disjoint (P.map O.fstMap) (O.Dq q ⊔ P.map (O.delta q)) := by
    rwa [sup_eq_left.mpr hx]
  have hlo := Submodule.finrank_map_le (O.delta q) P
  have hn : finrank ℝ O.X = O.n := rfl
  obtain ⟨N,hkN,hN,hdis,hint⟩ := extend_kernel _ _ _ _ _ _
    (chosen_eq hz ho hP he) hd' (O.n-k) (by omega) (by omega)
  obtain ⟨F,hF,hker⟩ := quotient_to_vec N (k:=k) (by omega)
  rw [← hker] at hkN hint hdis
  exact ⟨F,hF,O.attain_chosen F hF h0 h1 hP hkN hint hdis hE⟩

theorem gaps_eq {k : ℕ} (hk : k ≤ O.n) :
    O.gaps k = (fun h : ℕ => (h : ℝ)) '' Set.Iic (min O.cycles (min k (O.n - k))) := by
  refine Set.Subset.antisymm O.gaps_upper ?_
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨F,hF,hgap,_⟩ := O.attain hk hh (-1) (by decide) (by decide)
  exact ⟨F,hF,hgap⟩

theorem gaps_prescribed {k : ℕ} (hk : k ≤ O.n) (h : ℕ) (hpos : 1 ≤ h)
    (hh : h ≤ min O.cycles (min k (O.n - k))) (q : ℚ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    ∃ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F ∧
      (O.model F).gap = h ∧ (O.model F).Exception q := by
  obtain ⟨F,hF,hgap,he⟩ := O.attain hk hh q h0 h1
  exact ⟨F,hF,hgap,he hpos⟩

end Observations

end ThreeSensors

end
