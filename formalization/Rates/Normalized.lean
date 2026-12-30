module

public import Rates.TwoPivots

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Metric Offsets

variable {M : Model} {m d e : ℕ} {L : Kind → ℕ} {s : Shape} {w : Table m}

theorem table_pivot (h : w ∈ tables m L s) :
    ∃ a ∈ sphere (0:Angle) 1, ∀ ν, tag s ν = .line → Pivot (w ν) (ray ν a) := by
  have h0 : ∃ a ∈ sphere (0:Angle) 1, w none ≠ 0 → Pivot (w none) a := by
    by_cases hn : w none = 0
    · exact ⟨(1,0),by simp [Prod.norm_def],fun hh => (hh hn).elim⟩
    obtain ⟨a,ha,hp⟩ := pivot_unit hn
    exact ⟨a,ha,fun _ => hp⟩
  obtain ⟨a,ha,hp⟩ := h0
  refine ⟨a,ha,fun ν ht => ?_⟩
  obtain ⟨hg,_,hz⟩ := mem_tables.mp h ν
  rw [ht] at hg
  unfold ray
  split
  · subst ν; exact hp hg.1
  · exact pivot_axis hg.1 (hz (by assumption))

abbrev Base (m d : ℕ) := Kind → Fin m → Coords d

variable (F : Family M d) (A : M.Frame e)

def totalAction (L : Kind → ℕ) (w : Table m) : Base m d →ₗ[ℝ] M.EquationSpace :=
  ∑ ν, (action (F.gen ν) (L ν) (w ν)).comp (LinearMap.proj ν)

def sample (k : Kind → ℕ) (w : Table m) : Base m d →ₗ[ℝ] Coords e :=
  A.π.comp (totalAction F (lim k) w)

theorem total_apply (L : Kind → ℕ) (w : Table m) (x : Base m d) :
    totalAction F L w x = ∑ ν, action (F.gen ν) (L ν) (w ν) (x ν) := by
  simp [totalAction,LinearMap.sum_apply]

theorem total_lift (hL : ∀ ν, 0 < L ν) (h : w ∈ tables m L s) {a : Angle}
    (ha : ∀ ν, tag s ν = .line → Pivot (w ν) (ray ν a)) (v : Master d) :
    ∃ x, ‖x‖ ≤ 16 * (rho L s w:ℝ) * ‖v‖ ∧ totalAction F L w x = standard F s a v := by
  have h₁ (ν) : ∃ x, ‖x‖ ≤ 16 * ((tag s ν).q (L ν) (w ν):ℝ)^2 * ‖v ν‖ ∧
      action (F.gen ν) (L ν) (w ν) x = mix (tag s ν) (ray ν a) (F.gen ν) (v ν) := by
    obtain ⟨hg,he,_⟩ := mem_tables.mp h ν
    cases ht : tag s ν with
    | empty => exact ⟨0,by rw [norm_zero];positivity,by rw [map_zero];rfl⟩
    | line =>
      rw [ht] at hg
      exact line_lift _ (hL ν) hg.1 he (ha ν ht) _
    | plane =>
      rw [ht] at hg
      exact plane_lift _ (hL ν) hg he _ _
  choose x hx he using h₁
  refine ⟨x,(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun ν => ?_),?_⟩
  · have hq : ((tag s ν).q (L ν) (w ν):ℝ)^2 ≤ (rho L s w:ℝ) := by
      exact_mod_cast q_le_rho h ν
    exact (hx ν).trans (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num))
      (norm_le_pi_norm v ν) (norm_nonneg _) (by positivity))
  · rw [total_apply,standard_apply]
    exact Finset.sum_congr rfl fun ν _ => he ν

variable {z : Block → ℝ} {u : ℝ}

theorem sample_room (m : ℕ) (hf : M.Fits Set.univ z u) (s : Shape) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ w ∈ tables m (lim k) s,
      Room (sample F A k w) (levels (weight z u) s) (C*rho (lim k) s w) := by
  obtain ⟨D,hD,h⟩ := standard_room F A hf s
  refine ⟨16*D,by positivity,fun k w hw => ?_⟩
  obtain ⟨a,ha,hp⟩ := table_pivot hw
  rw [show (16:ℝ)*D*rho (lim k) s w = 16*rho (lim k) s w*D by ring]
  apply (h _ ha).lift (by positivity)
  intro p
  obtain ⟨y,hy,he⟩ := total_lift F (lim_pos k) hw hp p
  exact ⟨y,hy,congrArg A.π he⟩

theorem generators {n : ℕ} (hn : 2*e+2 ≤ n) (hf : M.Fits Set.univ z u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, ∃ x : Base (n+n) d, ‖x‖ ≤ 1 ∧
      ∀ s, 0 < levels (weight z u) s →
        ∀ w ∈ tables (n+n) (lim (bits (n+n) b (weight z u))) s,
          δ / 2^b < ‖sample F A (bits (n+n) b (weight z u)) w x‖ :=
  select_table hn (weight_nonneg hf.nonneg hf.star) (sample F A) (levels_le F A hf)
    (sample_room F A _ hf)

end ThreeSensors.Arrays

end
