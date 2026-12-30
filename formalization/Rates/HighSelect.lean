module

public import Rates.HighProducts

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Projection


open FD
open scoped Classical


theorem select {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) : ∃ a, f a ≤ avg f := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨a,(avg_const (I:=A) _).symm.le.trans (avg_mono fun i => ha i (Finset.mem_univ _))⟩

theorem choose_projection {I A X G K : Type} [Fintype A] [Fintype I] [Field K] [Fintype G]
    [AddCommGroup G] [Module K G] [Fintype X] [Nonempty X]
    {v : A → I → K} (hv : Function.Injective v) (Z : X → A) (w : X → A → ℝ)
    (hn : ∀ x a, 0 ≤ w x a) (hw : ∀ x, ∑ a, w x a = 1)
    (b : X → ℝ) (hb : ∀ x, 0 ≤ b x) {d : ℕ} (hd : 0 < d)
    (hs : ∀ x, 1 ≤ w x (Z x) * b x^d) {L : ℝ} (hL : 0 < L)
    (hl : L^d ≤ (Fintype.card G:ℝ)) :
    ∃ U : I → G, avg (fun x => flag (rival (w x) (fun a => project U (v a)) (Z x))) ≤
      avg b / L := by
  let f (U : I → G) (x) := flag (rival (w x) (fun a => project U (v a)) (Z x))
  obtain ⟨U,hU⟩ := select fun U => avg (f U)
  refine ⟨U,hU.trans ?_⟩
  rw [avg_comm f,div_eq_mul_inv (avg b),← avg_mul']
  apply avg_mono
  intro x
  rw [← div_eq_mul_inv]
  exact rival_score (hn x) (hw x) (fun (U : I → G) a => project U (v a))
    (by positivity : 0 < (Fintype.card G:ℝ))
    (fun _ _ h => collision (hv.ne h)) (Z x) hd (hb x) (hs x) hL hl

def tail (k : ℕ) := ((10000:ℝ)*k+1)^2 / 2^(23*k)
theorem tail_pos (k : ℕ) : 0 < tail k := by unfold tail;positivity

theorem ratio {k n : ℕ} {x : ℝ} (h : x ≤ ((10000:ℝ)*k+1)^2 * 2^(n*k)) :
    x / 2^((n+23)*k) ≤ tail k := by
  rw [add_mul,pow_add,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) (by positivity)

theorem room {n k d card w : ℕ} (h : (n+23)*d ≤ w) (hc : 2^(w*k) ≤ card) :
    ((2:ℝ)^((n+23)*k))^d ≤ (card:ℝ) := by
  rw [← pow_mul, mul_right_comm (n+23)]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_right k h)).trans (by exact_mod_cast hc)

variable {p k : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  [Fintype G] [Module (ZMod p) G]

theorem choose_S (hp : 128 < p) (hc : 2^(67090*k) ≤ Fintype.card G) :
    ∃ U : Slots (1000*k) → G, avg (fun x : Sample (1000*k) =>
      flag (rival probS (fun a => project U (reduce p symVal a)) (sums x))) ≤ tail k := by
  obtain ⟨U,hU⟩ := choose_projection (reduceS hp) (sums (m:=1000*k)) (fun _ => probS)
    (fun _ => probS_nn) (fun _ => probS_sum _) (fun x => total scoreS x.1)
    (fun x => total_nn scoreS_pos _) (d:=2) (by decide) total_S (by positivity)
    (room (n:=3352*10) (by decide) hc)
  exact ⟨U,hU.trans (ratio (score_bound scoreS_pos (by norm_num) moment_S k))⟩

theorem choose_T (hp : 2 < p) (hc : 2^(1130*k) ≤ Fintype.card G) :
    ∃ U : Slots (1000*k) → G, avg (fun x : Sample (1000*k) =>
      flag (rival (probT (sums x)) (fun a => project U (reduce p sumVal a)) (targets x))) ≤ tail k := by
  obtain ⟨U,hU⟩ := choose_projection (reduceT hp) (targets (m:=1000*k)) (fun x => probT (sums x))
    (fun _ => probT_nn _) (fun _ => probT_sum _) (fun x => total scoreT x.1)
    (fun x => total_nn scoreT_pos _) (d:=10) (by decide) total_T (by positivity)
    (room (n:=9*10) (by decide) hc)
  exact ⟨U,hU.trans (ratio (score_bound scoreT_pos (by norm_num) moment_T k))⟩

end ThreeSensors.Projection

end
