module

public import Rates.Completion

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.Exception

variable {M : Model} {q : ℚ} (h : M.Exception q)


def probe (h : M.Exception q) (i : Sensor) := (h.tagAt i).comp (M.slice i)
def form (h : M.Exception q) (i j : Sensor) (a b : ℚ) :=
  (a:ℝ) • h.probe i + (b:ℝ) • h.probe j
def hide (h : M.Exception q) (i j l : Sensor) (a b : ℚ) :=
  M.panel q i j l ⊓ (h.form i j a b).ker
def blank (h : M.Exception q) (i j l : Sensor) :=
  M.panel q i j l ⊓ (h.probe i).ker ⊓ (h.probe j).ker

variable {i j l : Sensor} {x : M.Blocks}
include h

theorem probe_eq (i : Sensor) (x : M.Blocks) : h.probe i x = h.tagAt i (x i) := rfl
theorem form_eq (i j : Sensor) (a b : ℚ) (x : M.Blocks) :
    h.form i j a b x = (a:ℝ) • h.probe i x + (b:ℝ) • h.probe j x := rfl
theorem mem_hide {a b : ℚ} :
    x ∈ h.hide i j l a b ↔ x ∈ M.panel q i j l ∧ h.form i j a b x = 0 := Iff.rfl
theorem mem_blank : x ∈ h.blank i j l ↔ x ∈ M.panel q i j l ∧
    h.probe i x = 0 ∧ h.probe j x = 0 := and_assoc
theorem blank_swap (i j l : Sensor) : h.blank j i l = h.blank i j l := by
  ext x
  rw [h.mem_blank,h.mem_blank,M.panel_swap]
  exact and_congr_right fun _ => and_comm
theorem hide_swap (i j l : Sensor) (a b : ℚ) : h.hide j i l b a = h.hide i j l a b := by
  ext x
  rw [h.mem_hide,h.mem_hide,M.panel_swap,h.form_eq,h.form_eq,add_comm]

theorem mem_equal : x ∈ h.hide i j l 1 (-1) ↔
    x ∈ M.panel q i j l ∧ h.probe i x = h.probe j x := by
  rw [h.mem_hide,h.form_eq]
  simp [← sub_eq_add_neg,sub_eq_zero]

theorem mem_left : x ∈ h.hide i j l 1 0 ↔
    x ∈ M.panel q i j l ∧ h.probe i x = 0 := by
  rw [h.mem_hide,h.form_eq]
  simp

theorem blank_le (i j l : Sensor) (a b : ℚ) : h.blank i j l ≤ h.hide i j l a b := by
  intro x hx
  obtain ⟨hm,hi,hj⟩ := h.mem_blank.mp hx
  rw [h.mem_hide,h.form_eq,hi,hj]
  exact ⟨hm,by simp⟩

variable (o : Order3 i j l)
include o

omit h in
theorem panel_fill {z w : M.EquationSpace} (hz : z ∈ M.fieldAt q i) (hw : w ∈ M.fieldAt q j) :
    ∃ v ∈ M.panel q i j l, v i = z ∧ v j = w := by
  exact ⟨o.put z w (M.complete l (z+w)),by rw [M.mem_panel];simp [hz,hw],by simp,by simp⟩

theorem probe_full (z w : M.Letter q) :
    ∃ v ∈ M.panel q i j l, h.probe i v = z ∧ h.probe j v = w := by
  obtain ⟨u,hu,he⟩ := h.tag_full i z
  obtain ⟨v,hv,hf⟩ := h.tag_full j w
  obtain ⟨x,hx,hi,hj⟩ := panel_fill o hu hv
  exact ⟨x,hx,by rwa [h.probe_eq,hi],by rwa [h.probe_eq,hj]⟩

theorem hide_dim {a : ℚ} (ha : a ≠ 0) (b : ℚ) :
    dimR (M.panel q i j l) - dimR (h.hide i j l a b) = M.rankLetter q := by
  have he : (M.panel q i j l).map (h.form i j a b) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,hx,hi,hj⟩ := h.probe_full o ((a:ℝ)⁻¹ • z) 0
    exact ⟨x,hx,by rw [h.form_eq,hi,hj,smul_zero,add_zero,smul_inv_smul₀ (by exact_mod_cast ha)]⟩
  have hl := dimR_map (h.form i j a b) (M.panel q i j l)
  rw [he] at hl
  have ht : dimR (⊤ : Submodule ℝ (M.Letter q)) = M.rankLetter q := by simp [dimR]
  rw [ht] at hl
  exact sub_eq_of_eq_add hl.symm

theorem blank_dim :
    dimR (M.panel q i j l) - dimR (h.blank i j l) = 2 * M.rankLetter q := by
  let F := (h.probe i).prod (h.probe j)
  have he : (M.panel q i j l).map F = ⊤ := by
    apply top_unique
    rintro ⟨z,w⟩ _
    obtain ⟨x,hx,hi,hj⟩ := h.probe_full o z w
    exact ⟨x,hx,Prod.ext hi hj⟩
  have hl := dimR_map F (M.panel q i j l)
  have hk : M.panel q i j l ⊓ F.ker = h.blank i j l := by
    ext x
    rw [h.mem_blank,Submodule.mem_inf,LinearMap.mem_ker]
    simp [F,Prod.ext_iff]
  rw [he,hk] at hl
  have ht : dimR (⊤ : Submodule ℝ (M.Letter q × M.Letter q)) = 2 * M.rankLetter q := by
    simp [dimR,Module.finrank_prod,two_mul]
  rw [ht] at hl
  linarith

theorem blank_proj : M.projS (h.blank i j l) i = M.node M.small i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hm,hi,_⟩ := h.mem_blank.mp hx
    exact (h.tag_zero (M.mem_panel.mp hm).1).mp hi
  intro z hz
  have hu := M.node_field q i hz
  obtain ⟨x,hx,hi,hj⟩ := panel_fill o hu (zero_mem _)
  refine ⟨x,h.mem_blank.mpr ⟨hx,?_,?_⟩,hi⟩
  · rw [h.probe_eq,hi]
    exact (h.tag_zero hu).mpr hz
  rw [h.probe_eq,hj,map_zero]

theorem left_proj : M.projS (h.hide i j l 1 0) i = M.node M.small i := by
  refine le_antisymm ?_ ((h.blank_proj o).ge.trans (M.projS_mono (h.blank_le ..) i))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hm,hi⟩ := h.mem_left.mp hx
  exact (h.tag_zero (M.mem_panel.mp hm).1).mp hi


end ThreeSensors.Model.Exception

end
