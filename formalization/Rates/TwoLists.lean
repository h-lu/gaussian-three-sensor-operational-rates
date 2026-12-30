module

public import Rates.Parent

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross


open Real FD
open scoped Classical

variable {I : Type} [Fintype I] [Nonempty I]

def fraction (D : Finset I) := qty D / (Fintype.card I : ℝ)

theorem fraction_bound {D : Finset I} {ρ c : ℝ} (hp : 0 < ρ) (E : I → ℝ)
    (h : qty D * ρ ≤ c * qty (Finset.univ : Finset I) + 4*ρ*(∑ p, E p)) :
    fraction D ≤ c / ρ + 4 * avg E := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  rw [fraction,avg,div_le_iff₀ hn,add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
  rw [show qty (Finset.univ : Finset I) = (Fintype.card I:ℝ) by simp [qty]] at h
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,mul_right_comm (c/ρ),div_mul_cancel₀ _ hp.ne']
  linarith

theorem two_lists (P L : Setoid I) (D : Finset I)
    {a b : ℝ} (ha : 0 ≤ a)
    (hg : ∀ i, ∀ T ⊆ cell L i, Distinct P T → (∀ j ∈ T, j ∉ D) → qty T ≤ exp a)
    (hw : ∀ i, ∀ T ⊆ cell L i, Distinct P T → qty T ≤ exp b) :
    h P L ≤ a + log 2 + b * fraction D := by
  let f (i : I) := a + log 2 + b * (if i ∈ D then 1 else 0)
  have he : avg f = a + log 2 + b * fraction D := by
    unfold f
    rw [avg_add,avg_const,avg_mul]
    simp [fraction,qty,avg]
  rw [← he]
  apply h_test
  intro i T ht hd
  have hz : exp (-log 2) + exp (-log 2) = 1 := by
    rw [exp_neg,exp_log (by norm_num)]
    norm_num
  rw [← Finset.sum_filter_add_sum_filter_not T (fun j => j ∈ D)]
  apply le_trans _ hz.le
  apply add_le_add
  · have hs := Finset.filter_subset (fun j => j ∈ D) T
    apply sum_exp_le (hw i _ (hs.trans ht) (fun j hj k hk => hd j (hs hj) k (hs hk)))
    intro j hj
    simp only [f,ite_eq_left (Finset.mem_filter.mp hj).2,mul_one]
    linarith
  have hs := Finset.filter_subset (fun j => j ∉ D) T
  apply sum_exp_le (hg i _ (hs.trans ht) (fun j hj k hk => hd j (hs hj) k (hs hk))
    (fun j hj => (Finset.mem_filter.mp hj).2))
  intro j hj
  simp only [f,ite_eq_right (Finset.mem_filter.mp hj).2,mul_zero,add_zero,le_refl]

omit [Nonempty I] [Fintype I] in
theorem bounded_neighbors {S : Finset I} (near : I → I → Prop) (hn : ∀ x, near x x)
    (hs : ∀ x y, near x y → near y x)
    (hv : ∀ L ⊆ S, (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ near x y) → L.card ≤ 15)
    {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ x ∈ S, qty (S.filter (near x)) ≤ K) : qty S ≤ 15*K := by
  let good (L : Finset I) := ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ near x y
  let H := S.powerset.filter good
  obtain ⟨L,hL,hm⟩ := Finset.exists_max_image H Finset.card (by exact ⟨∅,by simp [H,good]⟩)
  obtain ⟨hl,hf⟩ := Finset.mem_filter.mp hL
  have hl := Finset.mem_powerset.mp hl
  have hh : S ⊆ L.biUnion (fun x => S.filter (near x)) := by
    intro y hy
    by_contra h
    have he (x) (hx : x ∈ L) : ¬ near x y := fun e =>
      h (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hy,e⟩⟩)
    have hi : insert y L ∈ H := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hl),?_⟩
      intro x hx z hz hne h'
      rcases Finset.mem_insert.mp hx with hx' | hx' <;> rcases Finset.mem_insert.mp hz with hz' | hz'
      · exact hne (hx'.trans hz'.symm)
      · rw [hx'] at h';exact he z hz' (hs _ _ h')
      · rw [hz'] at h';exact he x hx' h'
      exact hf x hx' z hz' hne h'
    have hu := hm _ hi
    rw [Finset.card_insert_of_notMem (fun h => he y h (hn y))] at hu
    omega
  refine ((qty_le hh).trans qty_union_le).trans ((Finset.sum_le_sum
    (fun i hi => ht i (hl hi))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv L hl hf) hK

end ThreeSensors.Cross

end
