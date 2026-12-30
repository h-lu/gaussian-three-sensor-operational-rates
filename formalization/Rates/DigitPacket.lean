module

public import Rates.DigitCarries

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Packing


open Projection MeasureTheory
variable {r B p : ℕ}


/-- All modular decisions factor through the countable collection of floor data. -/
def readLast (B p : ℕ) (a : Table r) : GroupAt r p :=
  fun i => ((a ⟨r,by omega⟩ i - B * a ⟨r-1,by omega⟩ i : ℤ) : ZMod p)

theorem read_record (B p : ℕ) (x : Coords r) :
    readLast B p (record B x) = last B p x := rfl

theorem measurable_last (B p : ℕ) (f : Point (GroupAt r p) → ℝ) :
    Measurable (fun u : Input r => f (atLast B p u)) := by
  let k (s : Point (Table r)) :=
    f ((readLast B p s.1.1,readLast B p s.1.2),readLast B p s.2)
  have h := record_measurable B r
  exact (measurable_of_countable k).comp
    (((h.comp measurable_fst.fst).prodMk (h.comp measurable_fst.snd)).prodMk (h.comp measurable_snd))

theorem local_packet (B p : ℕ) {V : Type} [Fintype V] (v : GroupAt r p → V)
    (k : ℕ) (hk : Fintype.card V ≤ 2^k) :
    ∃ c : LocalCode (Coords r),
      (∀ x, ((c.send x).length : ℝ) ≤ k + (r:ℝ)*(r+1) + 1 + (r+1:ℝ)*(‖x‖+3)) ∧
      ∀ x y, c.send x = c.send y → Share B x y ∧ v (last B p x) = v (last B p y) := by
  classical
  obtain ⟨a,ha,he⟩ := LocalCode.packet (fun x : Coords r => ⌈‖x‖⌉₊) Quantize.round
    measurable_norm.nat_ceil Quantize.round_measurable (Quantize.box r) (fun n => (n+2)*r)
    Quantize.coarse_box (Quantize.card_box _)
  have hc : Fintype.card (Tags r × V) ≤ 2^(r*(r+1)+k) := by
    rw [Fintype.card_prod,pow_add]
    refine Nat.mul_le_mul ?_ hk
    simp only [Tags,Fintype.card_fun,Fintype.card_fin,pow_mul,le_refl]
  obtain ⟨f,hf,hl⟩ := LocalCode.fixed _ _ hc
  let emit (s : Table r) := false :: f (tags s,v (readLast B p s))
  have hlen (x) : (emit (record B x)).length = r*(r+1)+k+1 := by simp only [emit,List.length_cons,hl]
  let d : LocalCode (Coords r) :=
    { send := emit ∘ record B
      measurable := (measurable_of_countable _).comp (record_measurable _ _)
      prefixFree := by
        rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
        exact h.eq_of_length ((hlen x).trans (hlen y).symm)
      nonemptyWords := by rintro ⟨x,hx⟩;cases hx }
  refine ⟨a.append d,fun x => ?_,fun x y h => ?_⟩
  · change (((a.send x ++ emit (record B x)).length : ℕ) : ℝ) ≤ _
    rw [List.length_append,ha,hlen]
    push_cast
    nlinarith [Nat.ceil_lt_add_one (norm_nonneg x)]
  obtain ⟨h₁,h₂⟩ := (a.append_eq_iff d x y).mp h
  have hh := hf (List.cons.inj (show emit (record B x) = emit (record B y) from h₂)).2
  exact ⟨⟨(he _ _ h₁).2,congrArg Prod.fst hh⟩,congrArg Prod.snd hh⟩

end ThreeSensors.Packing

end
