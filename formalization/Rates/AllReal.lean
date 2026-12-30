module

public import Rates.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets
variable {M : Model} {d e m b : ℕ} {k : Kind → ℕ} {H K : ℝ}
variable (F : Family M d) (A : M.Frame e)

theorem scaled_size (m : ℕ) (hH : 0 < H) :
    ∃ g : ℕ, ∀ (b : ℕ) (k : Kind → ℕ) (v : Base m d), ‖v‖ ≤ 1 →
    ∀ i, ∀ x ∈ strings m k i, ‖A.get i (F.output (scaled H k b v) i x)‖ ≤ 2^(b+g) := by
  obtain ⟨C,hC,hc⟩ := F.coord_bound A
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt ((Fintype.card (Slot (grid m)):ℝ) * C * H)
    (by norm_num : (1:ℝ)<2)
  refine ⟨g,fun b k v hv i x hx => ?_⟩
  rw [Family.output,map_sum]
  calc
    _ ≤ ∑ _ : Slot (grid m), C * H * 2^b := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun a _ => ?_
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      apply (mul_le_mul (string_abs hx _) (hc _ _ _) (norm_nonneg _) (by positivity)).trans
      have hl : (0:ℝ) < lim k a.1 := Nat.cast_pos.mpr (lim_pos _ _)
      have ht : ‖v a.1 a.2‖ ≤ 1 :=
        (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans hv)
      rw [scaled,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)) hC.le)
        (by positivity : 0 ≤ (2:ℝ)^k a.1)).trans
      simp only [lim,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_add]
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left hg.le (by positivity))

include F in
theorem safe_pack (m : ℕ) (hk : A.Bound K) {z : Block → ℝ} {u : ℝ}
    (hn : 2*e+2 ≤ m) (hf : M.Fits Set.univ z u) :
    ∃ g : ℕ, ∀ b : ℕ, ∃ P : A.Pack (b+g) K,
      ∀ i, (2:ℝ)^((M.n i - M.grantRate z u i) * b -
        (Fintype.card Kind:ℝ)*(↑(m+m):ℝ)) ≤ (P.Z i).card := by
  obtain ⟨H,hH,hs⟩ := safe_exists F A hn hf hk.pos
  obtain ⟨g,hg⟩ := scaled_size F A (m+m) hH
  refine ⟨g,fun b => ?_⟩
  obtain ⟨v,hv,h⟩ := hs b
  let k := bits (m+m) b (weight z u)
  let P : A.Pack (b+g) K :=
    { E := StringAt (m+m)
      Z := strings (m+m) k
      f := F.output (scaled H k b v)
      ne := fun i => ⟨0,zero_string _ _ _⟩
      mem := fun _ _ hx => string_mem F hx
      size := hg b k v hv
      sep := h.sep hk
      cancel := h.cancel }
  refine ⟨P,fun i => ?_⟩
  rw [Model.grantRate,sub_sub_cancel]
  exact card_lower hf.nonneg hf.star (m:=m+m) (by omega) b i

end ThreeSensors.Arrays

namespace ThreeSensors.Model
open Filter

theorem Fits.overhead {M : Model} {z : Block → ℝ} {u : ℝ}
    (hf : M.Fits Set.univ z u) (hm : M.Valid) : M.BoundedOverhead (M.grantRate z u) := by
  obtain ⟨d,⟨F⟩⟩ := Offsets.family M
  obtain ⟨e,⟨A⟩⟩ := M.frame
  obtain ⟨K,hk⟩ := A.bound
  obtain ⟨g,hg⟩ := Arrays.safe_pack F A (2*e+2) hk le_rfl hf
  have ha := (hf.mono (Set.subset_univ _)).rate_nonneg M.inner_tests
  exact Frame.overhead hm hk ha (g:=g) (c:=(Fintype.card Offsets.Kind:ℝ) * (↑((2*e+2)+(2*e+2)):ℝ)) (by positivity) (Eventually.of_forall hg)

end ThreeSensors.Model

end
