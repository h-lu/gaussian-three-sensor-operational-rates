module

public import Rates.Condition

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors


open FD Real
abbrev BoxPoint (d m : ℕ) := Mesh d (2^m)

namespace BoxPoint
variable {d m : ℕ}

def val (n : ℕ) (x : BoxPoint d m) := Mesh.point ((2:ℝ)^n)⁻¹ x

theorem norm_val {n s : ℕ} (he : n = m+s) (x : BoxPoint d m) :
    ‖val n x‖ ≤ ((2:ℝ)^s)⁻¹ := by
  apply (Mesh.norm_point (h:=((2:ℝ)^n)⁻¹) (by positivity) x).trans_eq
  rw [he,pow_add]
  push_cast
  field_simp

theorem cell_val (n : ℕ) {x y : BoxPoint d m} :
    Quantize.round ((2:ℝ)^n • val n x) = Quantize.round ((2:ℝ)^n • val n y) ↔ x = y := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  funext k
  have he := congrFun h k
  simp only [Quantize.round,Pi.smul_apply,smul_eq_mul,val,Mesh.point,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2:ℝ)^n ≠ 0),one_mul,Int.floor_natCast,
    Int.natCast_inj] at he
  exact Fin.ext he

theorem card_log (d m : ℕ) :
    log (Fintype.card (BoxPoint d m)) = m * log 2 * d := by
  simp only [BoxPoint,card_mesh,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  ring

end BoxPoint

namespace Frame
variable {Ω : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : Frame Ω V} {L : D.Label} {d e : ℕ} {m : Ω → ℕ}

theorem near_box (Z : ∀ t, D.I t → BoxPoint d (m t)) {K : ℝ}
    (he : ∀ t x y, L t x y →
      (2:ℝ)^D.n t * ‖(BoxPoint.val (D.n t) (Z t x) - BoxPoint.val (D.n t) (Z t y))‖ ≤ K) :
    Allow D.w (cond (fun t => Setoid.ker (Z t)) L) 0 := by
  refine Allow.const D.pos (log 2 * ((d+1:ℝ)*(K+6))) fun t => ?_
  have ht : Setoid.ker (Z t) = grid (D.n t) (fun x => BoxPoint.val (D.n t) (Z t x)) :=
    Setoid.ext fun _ _ => (BoxPoint.cell_val _).symm
  rw [cond,ht,Pi.zero_apply,zero_add]
  exact h_near _ _ _ (he t)

theorem box_pair (f : (Coords d × Coords e) →ₗ[ℝ] V) (hf : Function.Injective f)
    (Z : ∀ t, D.I t → BoxPoint d (m t) × BoxPoint e (m t))
    (he : ∀ t x y, L t x y → D.x t x - D.x t y =
      f (BoxPoint.val (D.n t) (Z t x).1 - BoxPoint.val (D.n t) (Z t y).1,
        BoxPoint.val (D.n t) (Z t x).2 - BoxPoint.val (D.n t) (Z t y).2)) :
    Allow D.w (cond (fun t => Setoid.ker (Z t)) (fun t => D.view ⊥ t ⊓ L t)) 0 := by
  have hk : ((off ⊥).comp f).ker ≤ (LinearMap.id (R:=ℝ)).ker := by
    rw [LinearMap.ker_comp,ker_off]
    intro x hx
    exact (hf ((show f x = 0 from hx).trans (map_zero f).symm) : x = 0)
  obtain ⟨K,hK,hh⟩ := norm_of_ker_le hk
  let X t x := BoxPoint.val (D.n t) (Z t x).1
  let Y t x := BoxPoint.val (D.n t) (Z t x).2
  have hl (t) (x y : D.I t) (hxy : (D.view ⊥ t ⊓ L t) x y) :
      (2:ℝ)^D.n t * ‖X t x - X t y‖ ≤ K ∧ (2:ℝ)^D.n t * ‖Y t x - Y t y‖ ≤ K := by
    have hg := grid_close (n:=D.n t) (X:=fun k => off ⊥ (D.x t k)) hxy.1
    rw [← map_sub,he t x y hxy.2] at hg
    have hv := mul_le_mul_of_nonneg_left (hh (X t x - X t y,Y t x - Y t y))
      (by positivity : 0 ≤ (2:ℝ)^D.n t)
    rw [LinearMap.id_apply,Prod.norm_def,mul_max_of_nonneg _ _ (by positivity),mul_left_comm _ K] at hv
    exact max_le_iff.mp (hv.trans (mul_le_of_le_one_right hK.le hg))
  have ha := near_box (D:=D) (L:=fun t => D.view ⊥ t ⊓ L t)
    (fun t x => (Z t x).1) (fun t x y hxy => (hl t x y hxy).1)
  have hb := near_box (D:=D) (L:=fun t => D.view ⊥ t ⊓ L t)
    (fun t x => (Z t x).2) (fun t x y hxy => (hl t x y hxy).2)
  refine (ha.add hb).imp fun t => ?_
  have hz : Setoid.ker (Z t) = Setoid.ker (fun x => (Z t x).1) ⊓
      Setoid.ker (fun x => (Z t x).2) := ker_pair _ _
  simp only [Pi.zero_apply,cond,hz,add_zero,sub_zero]
  exact h_subadd _ _ _

theorem within_box {C K : Ω → Type}
    [∀ t, Fintype (C t)] [∀ t, Fintype (K t)] [∀ t, Nonempty (C t)] [∀ t, Nonempty (K t)]
    (f : (Coords d × Coords e) →ₗ[ℝ] V) (hf : Function.Injective f)
    {A : Submodule ℝ V} (ha : f.range ≤ A) (hd : dimR A = d + (e:ℝ))
    (E : ∀ t, D.I t ≃ C t × (BoxPoint d (m t) × BoxPoint e (m t)) × K t)
    (he : ∀ t x y, center (E t) x y → D.x t x - D.x t y =
      f (BoxPoint.val (D.n t) (E t x).2.1.1 - BoxPoint.val (D.n t) (E t y).2.1.1,
        BoxPoint.val (D.n t) (E t x).2.1.2 - BoxPoint.val (D.n t) (E t y).2.1.2))
    (hm : ∀ t, (D.n t:ℝ) - m t ≤ D.w t) :
    D.Within A (fun t => center (E t)) := by
  constructor
  · refine Allow.exact fun t => (h_zero ?_).le
    intro x y hxy
    have hx : off A (D.x t x - D.x t y) = 0 := by
      rw [← LinearMap.mem_ker,ker_off,he _ _ _ hxy]
      exact ha (LinearMap.mem_range_self _ _)
    rw [map_sub,sub_eq_zero] at hx
    change Quantize.round ((2:ℝ)^D.n t • off A (D.x t x)) =
      Quantize.round ((2:ℝ)^D.n t • off A (D.x t y))
    rw [hx]
  have hb := box_pair (D:=D) (L:=fun t => center (E t)) f hf
    (fun t x => (E t x).2.1) he
  have h' : Allow D.w (fun t => D.fine t * dimR A)
      (cond (fun t => Setoid.ker fun x => (E t x).2.1) (fun t => center (E t))) := by
    have hp := log_two_pos
    refine ⟨log 2 * (d+(e:ℝ)),by positivity,fun t => ?_⟩
    rw [cond,projected,Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity),
      BoxPoint.card_log,BoxPoint.card_log,hd]
    simp only [Frame.fine]
    linarith [mul_le_mul_of_nonneg_left (hm t) (by positivity : 0 ≤ log 2 * (d+(e:ℝ)))]
  refine (h'.add hb).imp fun t => ?_
  simp only [cond,Pi.zero_apply]
  linarith [h_triangle (Setoid.ker fun x => (E t x).2.1) (D.view ⊥ t) (center (E t))]
end Frame

end ThreeSensors

end
