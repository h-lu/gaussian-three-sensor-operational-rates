module

public import Rates.SmallRanks

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)


def modulus : M.Space := M.T ⊔ M.edgeSum M.small
def pencilBlock (q : ℚ) := M.slice 0 + (q:ℝ) • M.slice 1
def narrow (q : ℚ) : M.Family := M.N ⊓ M.modulus.comap (M.pencilBlock q)

def coeff (q : ℚ) : Sensor → ℚ := ![-q,1,q-1]

theorem coeff_ne {q : ℚ} (h : M.Exception q) (i : Sensor) : coeff q i ≠ 0 := by
  fin_cases i
  · exact neg_ne_zero.mpr h.1
  · exact one_ne_zero
  · exact sub_ne_zero.mpr h.2.1

theorem modulus_common : M.modulus ≤ M.commonImage := by
  rw [modulus,M.small_edges]
  exact sup_le M.T_common inf_le_right

theorem mem_narrow (q : ℚ) (x : M.Blocks) : x ∈ M.narrow q ↔
    x ∈ M.N ∧ x 0 + (q:ℝ) • x 1 ∈ M.modulus := Iff.rfl

theorem narrow_le (q : ℚ) : M.narrow q ≤ M.N := inf_le_left

theorem net_narrow (q : ℚ) : M.net M.small ≤ M.narrow q := by
  intro x hx
  have h := ((M.mem_cancel _ _).mp hx).1
  exact ⟨M.small_net_le hx,Submodule.mem_sup_right
    ((M.edgeSum M.small).add_mem (h 0).2 ((M.edgeSum M.small).smul_mem (q:ℝ) (h 1).2))⟩

variable {M} {q : ℚ} {x : M.Blocks}

theorem narrow_rel (hx : x ∈ M.narrow q) (i : Sensor) :
    x i - (coeff q i:ℝ) • x 1 ∈ M.modulus := by
  obtain ⟨h,h₀⟩ := (M.mem_narrow q x).mp hx
  have he := ((M.mem_cancel _ _).mp h).2
  rw [Fin.sum_univ_three,add_assoc] at he
  fin_cases i
  · simpa [coeff,sub_eq_add_neg] using h₀
  · simp [coeff]
  · have hz : x 2 = -(x 0 + x 1) := eq_neg_of_add_eq_zero_right (by rwa [add_assoc])
    change x 2 - ((q-1:ℚ):ℝ) • x 1 ∈ M.modulus
    rw [hz,Rat.cast_sub,Rat.cast_one]
    convert M.modulus.neg_mem h₀ using 1
    module

theorem narrow_common (h : M.Exception q) (hx : x ∈ M.narrow q) (i : Sensor) :
    x i ∈ M.commonImage := by
  have h1 : x 1 ∈ M.commonImage := by
    apply (M.common_eq _).mpr
    intro j
    have hj : x j ∈ M.U j := ((M.mem_cancel _ _).mp hx.1).1 _
    have hs := M.common_le_at j (M.modulus_common (narrow_rel hx j))
    have hn : (coeff q j:ℝ) ≠ 0 := by exact_mod_cast M.coeff_ne h j
    apply ((M.T ⊔ M.U j).smul_mem_iff hn).mp
    simpa using (M.T ⊔ M.U j).sub_mem (Submodule.mem_sup_right hj) hs
  simpa using M.commonImage.add_mem (M.modulus_common (narrow_rel hx i))
    (M.commonImage.smul_mem (coeff q i:ℝ) h1)

theorem narrow_small (h : M.Exception q) : M.narrow q ≤ M.cancel M.small := by
  intro x hx
  obtain ⟨hu,he⟩ := (M.mem_cancel _ _).mp hx.1
  exact (M.mem_cancel _ _).mpr ⟨fun i => ⟨hu i,narrow_common h hx i⟩,he⟩

theorem narrow_side (h : M.Exception q) (i : Sensor) :
    M.narrow q ⊓ M.vanish i = M.side M.small i := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  exact le_antisymm (inf_le_inf_right _ (narrow_small h))
    (le_inf ((M.side_in_net _ o).trans (M.net_narrow q)) inf_le_right)

variable (M)
theorem pencil_image (q : ℚ) : M.N.map (M.pencilBlock q) = M.E (.affine q) := by
  ext z
  rw [M.mem_E]
  simp only [Dir.fst_affine,Dir.snd_affine,one_smul]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨h,he⟩ := (M.mem_cancel _ _).mp hv
    rw [Fin.sum_univ_three] at he
    refine ⟨_,h 0,_,h 1,?_,rfl⟩
    rw [eq_neg_of_add_eq_zero_left he]
    exact neg_mem (h 2)
  · rintro ⟨x,hx,y,hy,hz,rfl⟩
    refine ⟨Order3.base.put x y (-(x+y)),(M.mem_cancel _ _).mpr ⟨fun i => ?_,?_⟩,?_⟩
    · fin_cases i
      · exact hx
      · exact hy
      · exact neg_mem hz
    · rw [Fin.sum_univ_three];simp
    · rfl

end ThreeSensors.Model

end
