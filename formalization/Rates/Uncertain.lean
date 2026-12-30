module

public import Rates.Marginals
public import Rates.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


open InformationTheory Real FD
namespace FD
variable {I : Type} [Fintype I] [Nonempty I]

theorem h_partial_word {A : Set Word} (hp : IsPrefixFree A) (L : Setoid I) {w : I → Word}
    (hw : ∀ i, w i ∈ A) (G : Set I) (hl : ∀ i ∈ G, ∀ j ∈ G, L i j → w i = w j) :
    h (Setoid.ker w) L ≤ log 2 * (1 + avg (Gᶜ.indicator fun i => ((w i).length:ℝ))) := by
  classical
  let c (i : I) := if i ∈ G then [true] else false :: w i
  have hc : IsPrefixFree (Set.range c) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    unfold c at *
    split_ifs at * <;> simp_all only [List.cons_prefix_cons,Bool.false_eq_true,
      Bool.true_eq_false,false_and]
    rw [hp _ (hw i) _ (hw j) he.2]
  have hn : [] ∉ Set.range c := by
    rintro ⟨i,hi⟩
    unfold c at hi
    split at hi <;> simp at hi
  have he : Setoid.ker c ⊓ L ≤ Setoid.ker w := by
    intro i j hij
    have h : c i = c j := hij.1
    unfold c at h
    split_ifs at h with hi hj hj
    · exact hl _ hi _ hj hij.2
    · simp at h
    · simp at h
    · exact (List.cons.inj h).2
  refine (h_le_of he).trans ((h_word L hc hn (fun i => Set.mem_range_self i)).trans_eq ?_)
  have hf (i) : ((c i).length:ℝ) =
      1 + Gᶜ.indicator (fun x => ((w x).length:ℝ)) i := by
    by_cases hi : i ∈ G <;> simp [c,hi,Set.indicator,add_comm]
  simp only [hf,avg_add,avg_const]

end FD
namespace Model
variable (M : Model) (c : M.Policy) (s : Seeds)

def LocalAt (n : ℕ) (S : Set M.X) : Prop :=
  ∀ i, ∀ x ∈ S, ∀ y ∈ S,
    grid n (fun z : M.X => off (M.reading i).ker z) x y →
      M.messages c (x,s) i = M.messages c (y,s) i

def sumBits (ω : M.Trial) := ∑ i, M.bits c i ω

def outside (S : Set M.X) : M.X → ℝ :=
  Sᶜ.indicator (fun x => M.sumBits c (x,s))

def loadAt (b : ℕ) (S : Set M.X) (x : M.X) :=
  M.penalty c b (x,s) + M.outside c s S x

theorem bits_le_sum (ω : M.Trial) (i : Sensor) : M.bits c i ω ≤ M.sumBits c ω :=
  Finset.single_le_sum (f:=fun j => M.bits c j ω)
    (fun j _ => zero_le_one.trans (M.bits_ge_one c j ω)) (Finset.mem_univ i)

theorem sumBits_nonneg (ω : M.Trial) : 0 ≤ M.sumBits c ω :=
  (zero_le_one.trans (M.bits_ge_one c 0 ω)).trans (M.bits_le_sum c ω 0)

theorem outside_nonneg (S : Set M.X) (x) : 0 ≤ M.outside c s S x :=
  Set.indicator_nonneg (fun _ _ => M.sumBits_nonneg c _) _

theorem penalty_le_load (b : ℕ) (S : Set M.X) (x) :
    M.penalty c b (x,s) ≤ M.loadAt c s b S x :=
  le_add_of_nonneg_right (M.outside_nonneg c s S x)

theorem load_one (b : ℕ) (S : Set M.X) (x) :
    1 ≤ M.loadAt c s b S x := (M.penalty_one _ _ _).trans (M.penalty_le_load _ _ _ _ _)

theorem load_nonneg (b : ℕ) (S : Set M.X) (x) :
    0 ≤ M.loadAt c s b S x := zero_le_one.trans (M.load_one _ _ _ _ _)

theorem h_locate {n : ℕ} {S : Set M.X} (hs : M.LocalAt c s n S)
    {I : Type} [Fintype I] [Nonempty I] (X : I → M.X) (b : ℕ) (i : Sensor) :
    h (Setoid.ker fun u => M.messages c (X u,s) i)
        (grid n (fun u => off (M.reading i).ker (X u))) ≤
      log 2 * (1 + avg (fun u => M.loadAt c s b S (X u))) := by
  refine (h_partial_word (c.prefixFree i) _
    (fun u => c.send_mem i (M.reading i (X u),s.1 i)) (X ⁻¹' S)
    (fun x hx y hy he => hs i _ hx _ hy he)).trans ?_
  apply mul_le_mul_of_nonneg_left _ log_two_pos.le
  apply add_le_add_right
  refine avg_mono fun u => ?_
  by_cases hu : X u ∈ S
  · rw [Set.indicator_of_notMem (by simpa using hu)]
    exact M.load_nonneg _ _ _ _ _
  rw [Set.indicator_of_mem (show u ∈ (X ⁻¹' S)ᶜ from hu)]
  apply (M.bits_le_sum c (X u,s) i).trans
  unfold loadAt outside
  rw [Set.indicator_of_mem (show X u ∈ Sᶜ from hu)]
  exact le_add_of_nonneg_left (zero_le_one.trans (M.penalty_one _ _ _))
end Model

end ThreeSensors

end
