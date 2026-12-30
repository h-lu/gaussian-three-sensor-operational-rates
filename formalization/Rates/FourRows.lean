module

public import Rates.Coordinate
public import Rates.Prices

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun

open FD
variable {Ω : Type*} {M : Model} (R : M.FiniteRun Ω)


def lengths (t : Ω) : Triple := fun i => R.rate i t

theorem total_eq (t : Ω) :
    R.totalSave t = R.D.scale t * (∑ i, M.n i) - ∑ i, R.lengths t i := by
  simp only [totalSave,save,lengths,Finset.sum_sub_distrib,Finset.mul_sum]

theorem n_half :
    Allow R.D.w (R.phi M.N)
      (fun t => R.D.scale t * (M.rd M.H + M.rd M.C₀ + M.ell/2)) := by
  have hs : Allow R.D.w (fun t => R.phi (M.Ki 0) t + R.phi (M.Ki 1) t + R.phi (M.Ki 2) t)
      (fun t => R.D.scale t * (M.rd M.H + 2 * M.rd M.C₀)) :=
    R.sides_bound Order3.base le_rfl
  have h := (((R.N_upper Order3.base).add hs).add (R.loss_nonneg M.N_le 0)).add
    ((R.loss_nonneg M.N_le 1).add (R.loss_nonneg M.N_le 2))
  refine (h.mul (1/2)).imp fun t => ?_
  rw [Pi.zero_apply,ell]
  linarith

theorem n_bound (hm : M.Valid) :
    Allow R.D.w (R.phi M.N)
      (fun t => R.D.scale t * (M.rd M.H + M.rd M.C₀ + M.tOf M.mOut)) := by
  rcases M.outer_tests.tight with h|⟨ξ,⟨i,rfl⟩,h⟩
  · rw [h];exact R.n_half
  · obtain ⟨j,l,o⟩ := Order3.with_first i
    rw [h]
    exact (R.coord_second o hm).imp fun t => by linarith

variable {i j l : Sensor} (o : Order3 i j l)
include o

theorem coupled :
    Allow R.D.w (fun t => R.phi (M.Ki j) t + R.phi (M.Ki l) t)
      (fun t => R.D.scale t * (M.qi i + M.rd M.C₀)) :=
  R.adjacent_charge o le_rfl

theorem triangle :
    Allow R.D.w (fun t => R.phi (M.Ki i) t + R.phi (M.Ki j) t + R.phi (M.Ki l) t)
      (fun t => R.phi M.KH t + R.D.scale t * M.rd M.C₀) :=
  R.net_lower o le_rfl

theorem b100 :
    Allow R.D.w (fun t => R.D.scale t * M.b100 i) (fun t => R.lengths t i) := by
  rw [M.b100_eq]
  refine (R.alone o).imp fun t => ?_
  unfold lengths save
  linarith

theorem double_bound :
    Allow R.D.w (fun t => R.phi M.N t + R.save i t)
      (fun t => R.D.scale t * (M.rd M.C₀ + min (M.w i + M.qi i) (M.g i + M.kap i))) := by
  rcases le_total (M.w i + M.qi i) (M.g i + M.kap i) with h|h
  · rw [min_eq_left h]
    refine ((((R.with_N o).add (R.coupled o)).add (R.loss_nonneg M.N_le j)).add
      (R.loss_nonneg M.N_le l)).imp fun t => ?_
    rw [Pi.zero_apply]
    linarith
  · rw [min_eq_right h]
    exact (((R.with_H o).add (R.triangle o)).add (R.coord_first o)).imp fun t => by linarith

variable (hm : M.Valid)
include hm

theorem b110 :
    Allow R.D.w (fun t => R.D.scale t * M.b110 i j)
      (fun t => R.lengths t i + R.lengths t j) := by
  rw [M.b110_eq o hm]
  have h : Allow R.D.w (R.phi (M.Ki l)) (fun t => R.D.scale t * M.qij i j) :=
    R.side_charge o.rot' le_rfl
  refine (((R.pair o hm).add h).add (R.loss_nonneg M.N_le l)).imp fun t => ?_
  rw [Pi.zero_apply]
  unfold save lengths
  linarith

theorem b211 :
    Allow R.D.w (fun t => R.D.scale t * M.b211 i j l)
      (fun t => (∑ a, R.lengths t a) + R.lengths t i) := by
  rw [M.b211_eq o hm]
  refine ((R.budget o hm).add (R.double_bound o)).imp fun t => ?_
  rw [R.total_eq,save]
  unfold lengths
  linarith

omit o in
theorem b111 :
    Allow R.D.w (fun t => R.D.scale t * M.b111 M.mOut)
      (fun t => ∑ a, R.lengths t a) := by
  rw [M.b111_eq hm]
  refine ((R.budget Order3.base hm).add (R.n_bound hm)).imp fun t => ?_
  rw [R.total_eq]
  linarith

omit o in
theorem price_lower {p : Triple} {σ : Equiv.Perm Sensor} (hp : 0 ≤ p) (h : decreasing p σ) :
    Allow R.D.w (fun t => R.D.scale t * M.price M.mOut p σ)
      (fun t => cost p (R.lengths t)) := by
  have o := Order3.of_perm σ
  have ha := (R.b100 o).mul (max (p (σ 0) - p (σ 1) - p (σ 2)) 0) (le_max_right _ _)
  have hb := (R.b110 o hm).mul (p (σ 1) - p (σ 2)) (sub_nonneg.mpr h.2)
  have hc := (R.b211 o hm).mul (min (p (σ 2)) (p (σ 0) - p (σ 1)))
    (le_min (hp _) (sub_nonneg.mpr h.1))
  have hd := (R.b111 hm).mul (max (p (σ 1) + p (σ 2) - p (σ 0)) 0) (le_max_right _ _)
  refine (((ha.add hb).add hc).add hd).imp fun t => ?_
  rw [h.cost_eq,M.price_comb]
  unfold combination
  linarith

end ThreeSensors.Model.FiniteRun

end
