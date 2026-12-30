module

public import Rates.BlockLists

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Cross.Board


open Real FD Quantize
open scoped Classical
variable {m d k b n g : ℕ} {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    [Nonempty I] [Nonempty J] [Nonempty Z]
    {Q : Board (Axis m b I) (Axis m b J) Z m d k}


def step (n : ℕ) := n - n/100

theorem range_step (hn : 100 ≤ n) : Range ((2:ℝ)^n) ((2:ℝ)^step n) ((2:ℝ)^(n/100)) where
  big := one_lt_pow₀ (by norm_num) (by omega)
  small := one_le_pow₀ (by norm_num)
  factor := one_le_pow₀ (by norm_num)
  expand := by rw [← pow_add,step,Nat.sub_add_cancel (by omega)]
  room := by rw [← pow_mul];exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem step_ratio (hn : 100 ≤ n) :
    log (203/202) + log (2+(step n:ℝ)) ≤ log (2+(n:ℝ)) := by
  rw [← log_mul (by norm_num) (by positivity)]
  apply log_le_log (by positivity)
  have h : 203*(2+step n) ≤ 202*(2+n) := by unfold step;omega
  have hh : (203:ℝ)*(2+step n) ≤ 202*(2+n) := by exact_mod_cast h
  linarith

theorem step_factor (hn : 100 ≤ n) :
    (n:ℝ)+3 ≤ 203*(2:ℝ)^(n/100) := by
  have h := Nat.lt_two_pow_self (n:=n/100)
  exact_mod_cast (show n+3 ≤ 203*2^(n/100) by omega)

def unitFee (m : ℕ) := (m:ℝ)*2*log 2
def fixedFee (m d k g : ℕ) :=
  log 15 + countLog m 1 + log 2 + 203*unitFee m * fee m d k g

theorem unit_nn (m : ℕ) : 0 ≤ unitFee m := by unfold unitFee;have := log_two_pos;positivity
theorem count_eq (m j : ℕ) : countLog m j = ((j:ℝ)+3) * unitFee m := by
  unfold countLog unitFee
  ring
theorem count_nn (m j : ℕ) : 0 ≤ countLog m j := by rw [count_eq];have := unit_nn m;positivity

theorem Filled.scale (hf : Q.Filled g) (hdim : m+k ≤ 8) (hn : n ≤ b) (h : 100 ≤ n) :
    FD.h (Q.cells (step n)) (Q.cells n ⊓ Q.labels) ≤
      fixedFee m d k g + (n+3:ℝ)*(4*unitFee m) * avg Q.loss := by
  let r := range_step h
  obtain ⟨D,hd,hl⟩ := hf.remove hn r hdim
  have hv := fraction_bound r.ppos Q.loss hd
  have ha : 0 ≤ log 15 + countLog m 1 :=
    add_nonneg (log_nonneg (by norm_num)) (count_nn _ _)
  refine (two_lists _ _ D ha ?_ (fun i _ hT => Q.coarse_list i hT)).trans ?_
  · intro i T hT ht hg
    have hh p (hp : p ∈ T) : Q.block n i = Q.block n p ∧ Q.label i = Q.label p :=
      (mem_cell _).mp (hT hp)
    exact Q.fine_list (fun p hp t ht => (hh _ hp).2.symm.trans (hh _ ht).2) ht fun U hu =>
      hl i U (fun p hp => mem_part.mpr ⟨Finset.mem_univ _,(hh p (hu hp)).1.symm⟩)
        (fun p hp => hg p (hu hp))
  have hm := mul_le_mul_of_nonneg_left hv (count_nn m n)
  have hc : countLog m n * (fee m d k g / (2:ℝ)^(n/100)) ≤
      203*unitFee m * fee m d k g := by
    rw [count_eq,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (step_factor h) (unit_nn m))
      (fee_pos m d k g).le).trans_eq (by ring)
  rw [mul_add] at hm
  have he : countLog m n * (4 * avg Q.loss) = (n+3:ℝ)*(4*unitFee m)*avg Q.loss :=
    by rw [count_eq];ring
  unfold fixedFee
  linarith only [hm,hc,he]

end ThreeSensors.Cross.Board

end
