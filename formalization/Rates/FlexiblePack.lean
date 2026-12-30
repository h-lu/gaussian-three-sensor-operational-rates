module

public import Rates.LocalBudget

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model


open MeasureTheory
variable {M : Model} {e n : ℕ} {A : M.Frame e} {K D : ℝ}

namespace Frame
def extra (_A : M.Frame e) (K D : ℝ) (i : Sensor) : ℝ :=
  2 + (M.uDim i+1:ℝ) * (K*D*((∫ ω, ‖ω.1‖ ∂M.law)+1)+3)

theorem Pack.modified (P : A.Pack n K) (hk : A.Bound K) (hm : M.Valid)
    (w : Sensor → ℕ) (hw : ∀ i, 2^((n+3)*M.uDim i) ≤ 2^(w i) * (P.Z i).card)
    (G : M.Modification D) :
    ∃ L : M.Codes, M.Budget L (fun i => w i + A.extra K D i) ∧ M.Serves G L n (6*K) := by
  let := hm.prob
  let Y (i : Sensor) := A.localMap i ∘ G.g i ∘ M.reading i
  have hy (i) : Measurable (Y i) := (A.localMap i).continuous_of_finiteDimensional.measurable.comp
    ((G.meas _).comp (M.reading i).continuous_of_finiteDimensional.measurable)
  have hY (i) := hm.linear_growth (Y i) (hy i) (D:=K*D) fun x =>
    (hk.localMap i _).trans ((mul_le_mul_of_nonneg_left (G.size i x) hk.pos.le).trans_eq
      (mul_assoc _ _ _).symm)
  choose c hi hc he using fun i => Quantize.average_translate (μ:=M.law)
    (fun ω => Y i ω.1) ((hy i).comp measurable_fst) (hY i).1 (P.ne i) (P.size i) (P.sep i) (hw i)
  let L : M.Codes := fun i => (c i).pull (A.localMap i ∘ G.g i)
    ((A.localMap i).continuous_of_finiteDimensional.measurable.comp (G.meas i))
  refine ⟨L,⟨hi,fun i => (hc i).trans ?_⟩,fun x y h z hz => ?_⟩
  · rw [add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hY i).2 le_rfl) (by positivity)))
  choose a ha b hb ht using fun i => he i (Y i x) (Y i y) (congrFun h i)
  have heq (i) : A.observed i z - A.observed i 0 = Y i x - Y i y := by
    simp [observed,hz,Y]
  have h' := P.diameter hk (x:=z) (y:=0) ha hb (fun i => by rw [heq];exact ht i)
  rwa [map_zero,sub_zero,norm_smul,Real.norm_of_nonneg (by positivity)] at h'

end Frame

def Flexible (M : Model) (a : Triple) : Prop :=
  ∀ D ε : ℝ, 0 < ε → ∃ H : ℝ, 0 ≤ H ∧ ∀ (b : ℕ) (G : M.Modification D),
    ∃ L : M.Codes, M.Budget L (linearBudget a b H) ∧ M.Serves G L b ε

theorem Fits.flexible {z : Block → ℝ} {u : ℝ}
    (hf : M.Fits Set.univ z u) (hm : M.Valid) : M.Flexible (M.grantRate z u) := by
  intro D ε hε
  obtain ⟨d,⟨F⟩⟩ := Offsets.family M
  obtain ⟨e,⟨A⟩⟩ := M.frame
  obtain ⟨K,hk⟩ := A.bound
  obtain ⟨g,hg⟩ := Arrays.safe_pack F A (2*e+2) hk le_rfl hf
  let c := (Fintype.card Offsets.Kind:ℝ) * (↑((2*e+2)+(2*e+2)):ℝ)
  have hc : 0 ≤ c := by unfold c;positivity
  let a := M.grantRate z u
  have ha : 0 ≤ a := (hf.mono (Set.subset_univ _)).rate_nonneg M.inner_tests
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (6*K/ε) (by norm_num : (1:ℝ)<2)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i =>
    a i * s + c + (g+3:ℝ)*M.uDim i + 1 + A.extra K D i)
  refine ⟨max C 0,le_max_right _ _,fun b G => ?_⟩
  obtain ⟨P,hp⟩ := hg (b+s)
  obtain ⟨L,hL,he⟩ := P.modified hk hm _ (Frame.enough (c:=c) P hp) G
  refine ⟨L,hL.mono (fun i => ?_),fun x y h z hz => ?_⟩
  · have hi : 0 ≤ a i := ha i
    have h₁ := Nat.ceil_lt_add_one (show 0 ≤ a i * (↑(b+s):ℝ) + c + (g+3:ℝ)*M.uDim i by positivity)
    have h₂ : a i * s + c + (g+3:ℝ)*M.uDim i + 1 + A.extra K D i ≤ max C 0 :=
      (hC (Set.mem_range_self i)).trans (le_max_left _ _)
    change (↑⌈a i * (↑(b+s):ℝ) + c + (g+3:ℝ)*M.uDim i⌉₊:ℝ) + A.extra K D i ≤ a i * b + _
    push_cast at h₁ ⊢
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^s)
  rw [mul_comm ε]
  refine le_trans ?_ (div_lt_iff₀ hε |>.mp hs).le
  rw [show (2:ℝ)^b * ‖M.F z‖ * 2^s = 2^(b+s)*‖M.F z‖ by rw [pow_add];ring]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ g))
    (norm_nonneg _)).trans (he x y h z hz)

theorem Valid.flex_total (hm : M.Valid) (hn : ¬ M.irrationalMajority) :
    ∃ a : Triple, 0 ≤ a ∧ (∑ i, a i) = M.b111 M.mIn ∧ M.Flexible a := by
  obtain ⟨z,u,hf,he⟩ := hm.price_witness (M.real_tests hn)
    (show decreasing 1 1 from ⟨le_rfl,le_rfl⟩)
  refine ⟨_,(hf.mono (Set.subset_univ _)).rate_nonneg M.inner_tests,?_,hf.flexible hm⟩
  rw [cost_all] at he
  norm_num [price] at he
  exact he


end ThreeSensors.Model

end
