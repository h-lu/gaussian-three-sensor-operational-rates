module

public import Rates.FirstHit

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Quantize


open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n w : ℕ} {A : Type} {Z : Finset A} {f : A → Coords m}

theorem quotient_packet (w : ℕ) (r : Coords m → ℕ) (hr : Measurable r) :
    ∃ c : LocalCode (Coords m),
      (∀ x, (c.send x).length = r x / 2^w + 1 + w) ∧
      ∀ x y, c.send x = c.send y → r x = r y := by
  obtain ⟨c,hl,he⟩ := LocalCode.packet (fun x => r x / 2^w) (fun x => r x % 2^w)
    ((measurable_of_countable (fun k : ℕ => k / 2^w)).comp hr)
    ((measurable_of_countable (fun k : ℕ => k % 2^w)).comp hr)
    (fun _ => Finset.range (2^w)) (fun _ => w)
    (fun _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))) (by simp)
  refine ⟨c,hl,fun x y h => ?_⟩
  obtain ⟨h₁,h₂⟩ := he x y h
  exact (Nat.mod_add_div (r x) (2^w)).symm.trans (by rw [h₁,h₂,Nat.mod_add_div])

theorem average_translate (X : Ω → Coords m) (hx : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖) μ)
    (hz : Z.Nonempty) (hb : ∀ a ∈ Z, ‖f a‖ ≤ 2^n)
    (hinj : ∀ a ∈ Z, ∀ b ∈ Z, ‖f a - f b‖ ≤ 1 → a = b)
    (hw : 2^((n+3)*m) ≤ 2^w * Z.card) :
    ∃ c : LocalCode (Coords m),
      Integrable (fun ω => ((c.send (X ω)).length : ℝ)) μ ∧
      (∫ ω, ((c.send (X ω)).length : ℝ) ∂μ) ≤ w + 2 + (m+1:ℝ) * ((∫ ω, ‖X ω‖ ∂μ)+3) ∧
      ∀ x y, c.send x = c.send y → ∃ a ∈ Z, ∃ b ∈ Z,
        ‖(2:ℝ)^n • (x-y) - (f a - f b)‖ ≤ 2 := by
  classical
  let W := Z.image (round ∘ f)
  have hW : W.card = Z.card :=
    Finset.card_image_of_injOn fun a ha b hb he => hinj a ha b hb (round_close he)
  let S := fun v => W.image fun z => v-z
  have hs (v) : (S v).card = Z.card :=
    (Finset.card_image_of_injective _ (fun _ _ h => sub_right_injective h)).trans hW
  have hd (v) (hv : v ∈ box m n) : S v ⊆ box m (n+1) := by
    refine Finset.image_subset_iff.mpr fun z hz => ?_
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact box_sub hv (round_box (hb _ ha))
  let idx (x : Coords m) := round (fine n x)
  have hidx : Measurable idx := round_measurable.comp (fine_measurable _)
  obtain ⟨t,r,ht,hr,he⟩ := Hits.mean (μ:=μ) (f:=fun z => idx (X z))
    (hidx.comp hx) (fun z => fine_box _ _) hd
    (fun _ _ => Finset.image_nonempty.mpr (Finset.image_nonempty.mpr hz))
    (k:=w) (fun v _ => by rw [hs]; exact (card_box _ _).trans hw)
  obtain ⟨c,hc,hc'⟩ := LocalCode.packet (fun x : Coords m => ⌈‖x‖⌉₊) round
    measurable_norm.nat_ceil round_measurable (box m) (fun k => (k+2)*m) coarse_box (card_box _)
  obtain ⟨d,hl,hl'⟩ := quotient_packet w (fun x => r (idx x)) ((measurable_of_countable r).comp hidx)
  let G (ω : Ω) := (↑(r (idx (X ω)) / 2^w : ℕ) : ℝ) + 1 + w + (m+1:ℝ) * (‖X ω‖+3)
  have hG : Integrable G μ := ((hr.add (integrable_const _)).add
    (integrable_const _)).add ((hi.add (integrable_const _)).const_mul _)
  let p := c.append d
  let L (ω : Ω) := ((p.send (X ω)).length : ℝ)
  have hL (ω : Ω) : L ω ≤ G ω := by
    dsimp only [L,p,LocalCode.append,G]
    rw [List.length_append,hc,hl]
    push_cast
    nlinarith [Nat.ceil_lt_add_one (norm_nonneg (X ω))]
  have hm : Measurable L :=
    (measurable_of_countable (fun v : Word => (v.length:ℝ))).comp (p.measurable.comp hx)
  have hL' : Integrable L μ := hG.mono' hm.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (show 0 ≤ L ω from Nat.cast_nonneg _)]
                            exact hL ω)
  refine ⟨p,hL', (integral_mono hL' hG hL).trans ?_,?_⟩
  · unfold G
    rw [integral_add (show Integrable (fun ω => (↑(r (idx (X ω)) / 2^w : ℕ) : ℝ) + 1 + w) μ
      from (hr.add (integrable_const _)).add (integrable_const _))
      (show Integrable (fun ω => (m+1:ℝ) * (‖X ω‖+3)) μ from
        (hi.add (integrable_const _)).const_mul _),integral_add
      (show Integrable (fun ω => (↑(r (idx (X ω)) / 2^w : ℕ) : ℝ) + 1) μ
      from hr.add (integrable_const _)) (integrable_const _),integral_add hr (integrable_const _),
      integral_const_mul,integral_add hi (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    linarith
  · intro x y h
    obtain ⟨h₁,h₂⟩ := (c.append_eq_iff d _ _).mp h
    have he := hl' _ _ h₂
    have hhit (u : Coords m) : ∃ a ∈ Z, idx u = t (r (idx u)) + round (f a) := by
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (ht _ (fine_box n u))
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨a,ha,sub_eq_iff_eq_add.mp eq⟩
    obtain ⟨a,ha,hx⟩ := hhit x
    obtain ⟨b,hb,hy⟩ := hhit y
    rw [he] at hx
    exact ⟨a,ha,b,hb,same_translate (hc' _ _ h₁).2 hx hy⟩

end ThreeSensors.Quantize

end
