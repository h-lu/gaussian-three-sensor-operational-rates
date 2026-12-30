module

public import Rates.MinorCount

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Arrays



open Offsets

inductive Mode where
  | empty | line | plane
  deriving DecidableEq

instance : Fintype Mode := ⟨{.empty,.line,.plane}, fun t => by cases t <;> simp⟩

def Mode.rk : Mode → ℕ
  | .empty => 0
  | .line => 1
  | .plane => 2

def Mode.good {m : ℕ} (t : Mode) (v : Rows m) : Prop :=
  match t with
  | .empty => v = 0
  | .line => v ≠ 0 ∧ minors v = 0
  | .plane => 0 < minors v

instance {m : ℕ} (t : Mode) (v : Rows m) : Decidable (t.good v) := by
  cases t <;> unfold Mode.good <;> infer_instance

def Mode.q {m : ℕ} (t : Mode) (L : ℕ) (v : Rows m) : ℕ :=
  match t with
  | .empty => 1
  | .line => ratio L v
  | .plane => pRatio L v

def Mode.C (t : Mode) (n : ℕ) : ℕ :=
  match t with
  | .empty => 1
  | .line => 2 * (18 * 3^(n+n))
  | .plane => 2 * 324^n

theorem Mode.q_pos {m L : ℕ} {t : Mode} {v : Rows m} (h : t.good v) (he : entries v ≤ L) :
    1 ≤ t.q L v := by
  cases t with
  | empty => exact le_rfl
  | line => exact Nat.div_pos he (Nat.pos_of_ne_zero (mt entries_eq_zero.mp h.1))
  | plane => exact (pRatio_prop h he).1

theorem Mode.sum_le {n L e : ℕ} (hn : 2*e+2 ≤ n) (hL : 0 < L)
    (S : Finset (Rows (n+n))) {t : Mode} (h : ∀ v ∈ S, t.good v ∧ entries v ≤ L) :
    ∑ v ∈ S, ((t.q L v)^2)^e ≤ t.C n * L^((n+n)*t.rk) := by
  simp only [← pow_mul]
  cases t with
  | empty =>
    have hs : S ⊆ {0} := fun v hv => Finset.mem_singleton.mpr (h v hv).1
    simpa [Mode.q,Mode.C,Mode.rk] using Finset.card_le_card hs
  | line =>
    refine (one_moment (by omega : 2*e+2 ≤ n+n) (by omega) S (L:=L) ?_).trans_eq ?_
    · exact fun v hv => ⟨(h v hv).1.1,(h v hv).1.2,(h v hv).2⟩
    · simp [Mode.C,Mode.rk,mul_pow,mul_assoc]
  | plane =>
    refine (two_moment hn hL S h).trans_eq ?_
    rw [mul_pow,← pow_mul,Mode.C,Mode.rk,mul_assoc,show 4*n = (n+n)*2 by omega]

abbrev Shape := Finset Block × Mode
abbrev Table (m : ℕ) := Kind → Rows m

def tag (s : Shape) : Kind → Mode
  | none => s.2
  | some S => if S ∈ s.1 then .line else .empty

def choices (m L : ℕ) (ν : Kind) (t : Mode) : Finset (Rows m) :=
  (Fintype.piFinset fun _ : Fin m => tile L).filter
    fun v => t.good v ∧ (ν ≠ none → ∀ j, (v j).2 = 0)

def tables (m : ℕ) (L : Kind → ℕ) (s : Shape) : Finset (Table m) :=
  Fintype.piFinset fun ν => choices m (L ν) ν (tag s ν)

def rho {m : ℕ} (L : Kind → ℕ) (s : Shape) (w : Table m) : ℕ :=
  ∏ ν, ((tag s ν).q (L ν) (w ν))^2

variable {m : ℕ} {L : Kind → ℕ} {s : Shape} {w : Table m}

theorem mem_tables : w ∈ tables m L s ↔ ∀ ν, (tag s ν).good (w ν) ∧
    entries (w ν) ≤ L ν ∧ (ν ≠ none → ∀ j, (w ν j).2 = 0) := by
  simp only [tables,choices,Fintype.mem_piFinset,Finset.mem_filter,mem_tile,entries_le]
  exact forall_congr' fun _ => and_left_comm

theorem q_le_rho (h : w ∈ tables m L s) (ν : Kind) :
    ((tag s ν).q (L ν) (w ν))^2 ≤ rho L s w := by
  refine Finset.single_le_prod (f:=fun i => ((tag s i).q (L i) (w i))^2) ?_ (Finset.mem_univ ν)
  intro i _
  obtain ⟨hg,he,_⟩ := mem_tables.mp h i
  exact Nat.one_le_pow _ _ (Mode.q_pos hg he)

theorem rho_pos (h : w ∈ tables m L s) : 1 ≤ rho L s w := by
  obtain ⟨hg,he,_⟩ := mem_tables.mp h none
  exact (Nat.one_le_pow _ _ (Mode.q_pos hg he)).trans (q_le_rho h none)

theorem rho_sum {n e : ℕ} (hn : 2*e+2 ≤ n) (hL : ∀ ν, 0 < L ν) (s : Shape) :
    ∑ w ∈ tables (n+n) L s, (rho L s w)^e ≤
      ∏ ν, (tag s ν).C n * L ν ^ ((n+n)*(tag s ν).rk) := by
  simp only [rho,← Finset.prod_pow,tables]
  rw [← Finset.prod_univ_sum _ (fun ν v => ((tag s ν).q (L ν) v ^ 2)^e)]
  refine Finset.prod_le_prod fun ν _ => Mode.sum_le hn (hL ν) _ ?_
  intro v hv
  obtain ⟨hv',hg,_⟩ := Finset.mem_filter.mp hv
  exact ⟨hg,entries_le.mpr fun i => mem_tile.mp (Fintype.mem_piFinset.mp hv' i)⟩

end ThreeSensors.Arrays

end
