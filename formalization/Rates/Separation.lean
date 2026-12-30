module

public import Rates.Classify
public import Rates.PackOverhead

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets

variable {M : Model} {m d e b : ℕ} {k : Kind → ℕ} {H K : ℝ}

def scaled (H : ℝ) (k : Kind → ℕ) (b : ℕ) (v : Base m d) (a : Slot (grid m)) : Coords d :=
  (H * 2^b) • (lim k a.1:ℝ)⁻¹ • v a.1 a.2

variable (F : Family M d) (A : M.Frame e)

theorem scaled_sum (H : ℝ) (k : Kind → ℕ) (b : ℕ) (v : Base m d)
    (x y : Sensor → StringAt m) :
    A.π (∑ i, (F.output (scaled H k b v) i (x i) - F.output (scaled H k b v) i (y i))) =
      (H * 2^b) • sample F A k (diff x y) v := by
  rw [F.sum_output,Fintype.sum_sigma,sample,LinearMap.comp_apply,← map_smul,total_apply,
    Finset.smul_sum]
  apply congrArg A.π
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [action_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul (F.agg (delta x y) ⟨ν,j⟩) _ _

def Safe (k : Kind → ℕ) (K : ℝ) (g : Slot (grid m) → Coords d) : Prop :=
  ∀ x y : Sensor → StringAt m, (∀ i, x i ∈ strings m k i) → (∀ i, y i ∈ strings m k i) →
    ‖A.π (∑ i, (F.output g i (x i) - F.output g i (y i)))‖ ≤ 6*K → delta x y = 0

theorem safe_exists {n : ℕ} (hn : 2*e+2 ≤ n) {z : Block → ℝ} {u : ℝ}
    (hf : M.Fits Set.univ z u) (hK : 0 < K) :
    ∃ H : ℝ, 0 < H ∧ ∀ b : ℕ, ∃ v : Base (n+n) d, ‖v‖ ≤ 1 ∧
      Safe F A (bits (n+n) b (weight z u)) K (scaled H (bits (n+n) b (weight z u)) b v) := by
  obtain ⟨δ,hδ,h⟩ := generators F A hn hf
  refine ⟨6*K/δ,by positivity,fun b => ?_⟩
  obtain ⟨v,hv,he⟩ := h b
  refine ⟨v,hv,fun x y hx hy hp => ?_⟩
  by_contra hn'
  obtain ⟨s,hs⟩ := classify hx hy
  have ht := he s (levels_pos (weight_nonneg hf.nonneg hf.star) hx hy hn' hs) _ hs
  rw [scaled_sum,norm_smul,Real.norm_of_nonneg (by positivity)] at hp
  have hlt := (mul_lt_mul_of_pos_left ht (by positivity : 0 < 6*K/δ * 2^b)).trans_le hp
  rw [show 6*K/δ * 2^b * (δ/2^b) = 6*K by field_simp] at hlt
  exact lt_irrefl _ hlt

variable {F A} {g : Slot (grid m) → Coords d}

theorem Safe.cancel (h : Safe F A k K g) (x y : Sensor → StringAt m)
    (hx : ∀ i, x i ∈ strings m k i) (hy : ∀ i, y i ∈ strings m k i)
    (hp : ‖A.π (∑ i, (F.output g i (x i) - F.output g i (y i)))‖ ≤ 6*K) :
    (∑ i, (F.output g i (x i) - F.output g i (y i))) = 0 := by
  rw [F.sum_output,h x y hx hy hp]
  simp [Family.agg]

theorem Safe.sep (h : Safe F A k K g) (hk : A.Bound K) (i : Sensor)
    (x : StringAt m) (hx : x ∈ strings m k i) (y : StringAt m) (hy : y ∈ strings m k i)
    (hp : ‖A.get i (F.output g i x) - A.get i (F.output g i y)‖ ≤ 1) : x = y := by
  apply delta_single (i:=i)
  apply h _ _ (single_string hx) (single_string hy)
  rw [Finset.sum_eq_single i,Pi.single_eq_same,Pi.single_eq_same]
  · have ht := (hk.proj i _).trans (mul_le_mul_of_nonneg_left hp hk.pos.le)
    rw [map_sub,A.recover i _ (string_mem F hx),A.recover i _ (string_mem F hy)] at ht
    exact ht.trans (by linarith [hk.pos])
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,F.output_zero,sub_self]
  · simp

end ThreeSensors.Arrays

end
