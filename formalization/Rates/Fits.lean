module

public import Rates.StarChoice

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model

variable (M : Model)

structure Fits (L : Set Dir) (z : Block → ℝ) (u : ℝ) : Prop where
  nonneg : 0 ≤ z
  star : 0 ≤ u
  test : ∀ J, ∑ b ∈ J, z b ≤ M.capacity L u J

def grant (z : Block → ℝ) (u : ℝ) (i : Sensor) := u + incident z i

def grantRate (z : Block → ℝ) (u : ℝ) : Triple := fun i => M.n i - grant z u i

theorem quotientRank_rd (J : Finset Block) (E : Plane) :
    (M.quotientRank J E : ℝ) = M.rd (M.group J ⊔ M.mixed E) := by rw [sup_comm]; rfl

variable {M} {z : Block → ℝ} {u t : ℝ} {L : Set Dir}

theorem fits_rat_iff : M.Fits Dir.rational z u ↔ M.Admissible z u := by
  constructor
  · intro h
    refine ⟨h.nonneg,h.star,?_⟩
    intro J E
    have hh := le_br_iff.mp (h.test J)
    rw [M.quotientRank_rd]
    rcases plane_cases E with rfl|⟨q,rfl⟩|rfl|rfl
    · simpa using hh.1
    · rw [M.mixed_slope,dim_slope,Nat.cast_one,one_mul,add_comm]
      exact hh.2.1 _ (.inr ⟨q,rfl⟩)
    · rw [M.mixed_vert,dim_vertical,Nat.cast_one,one_mul,add_comm]
      exact hh.2.1 _ (.inl rfl)
    · rw [M.mixed_full,dim_plane,Nat.cast_ofNat,add_comm]
      exact hh.2.2
  · intro h
    refine ⟨h.ordinary,h.star,fun J => le_br_iff.mpr ⟨?_,?_,?_⟩⟩
    · have he := h.rank J ⊥
      rw [M.quotientRank_rd] at he
      simpa using he
    · rintro ξ (rfl|⟨q,rfl⟩)
      · have he := h.rank J vertical
        rw [M.quotientRank_rd,M.mixed_vert,dim_vertical,Nat.cast_one,one_mul,add_comm] at he
        exact he
      · have he := h.rank J (slope q)
        rw [M.quotientRank_rd,M.mixed_slope,dim_slope,Nat.cast_one,one_mul,add_comm] at he
        exact he
    · have he := h.rank J ⊤
      rw [M.quotientRank_rd,M.mixed_full,dim_plane,Nat.cast_ofNat,add_comm] at he
      exact he

theorem Fits.mono (h : M.Fits L z u) {L' : Set Dir} (hl : L' ⊆ L) : M.Fits L' z u := by
  refine ⟨h.nonneg,h.star,fun J => le_br_iff.mpr ?_⟩
  obtain ⟨a,b,c⟩ := le_br_iff.mp (h.test J)
  exact ⟨a,fun ξ hξ => b ξ (hl hξ),c⟩

theorem Fits.single (h : M.Fits L z u) (ht : M.LineTests L t) (i : Sensor) :
    grant z u i ≤ M.v i := by
  obtain ⟨j,l,o⟩ := Order3.with_first i
  have hh := h.test (Prefix.fourth i j l true)
  rw [capacity,M.group_heavy o,M.br_U i (ht.coord i) h.star, ← (Prefix.totals o z).1] at hh
  exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp (le_min_iff.mp hh).1)

theorem Fits.rate_nonneg (h : M.Fits L z u) (ht : M.LineTests L t) :
    0 ≤ M.grantRate z u := fun i => sub_nonneg.mpr ((h.single ht i).trans (M.v_le_n i))

theorem Fits.pair (h : M.Fits L z u) (hm : M.Valid) {i j l : Sensor} (o : Order3 i j l) :
    grant z u i + grant z u j ≤ M.Q + M.qij i j := by
  have hp := h.test (Prefix.second i j)
  have hq := h.test (Prefix.sixth i j l)
  rw [capacity,M.group_second] at hp
  rw [capacity,M.br_full (M.rd_sixth o hm) _ h.star] at hq
  have h₁ : (∑ b ∈ Prefix.second i j, z b) ≤ M.qij i j := hp.trans (M.br_zero _ _ _)
  unfold grant
  linarith only [h₁,hq,(Prefix.totals o z).2.1]

theorem Fits.total (h : M.Fits L z u) (hm : M.Valid) (ht : M.LineTests L t) :
    (∑ i, grant z u i) ≤ M.Q + M.rd M.C₀ + M.rd M.H + t := by
  have hp := h.test (Prefix.fourth 0 1 2 false)
  have ha := h.test Finset.univ
  have hq := h.test Prefix.first
  rw [capacity,M.group_balanced Order3.base] at hp
  rw [capacity,M.br_full (M.rd_all hm) _ h.star] at ha
  rw [capacity,M.group_first] at hq
  rw [Fin.sum_univ_three]
  unfold grant
  linarith only [hq.trans (M.br_zero _ _ _),hp,ha,M.br_H_le ht u,
    (Prefix.totals Order3.base z).2.2.2]

theorem Fits.doubled (h : M.Fits L z u) (hm : M.Valid) (ht : M.LineTests L t)
    {i j l : Sensor} (o : Order3 i j l) :
    (∑ a, grant z u a) + grant z u i ≤ M.Q + M.rd M.C₀ +
      min (M.w i + M.qi i) (M.g i + M.kap i) := by
  have h₁ := h.test Prefix.first
  have h₃ := h.test (Prefix.third i j l)
  have h₅ := h.test (Prefix.fifth i j l)
  have ha := h.test Finset.univ
  rw [capacity,M.br_full (M.rd_all hm) _ h.star] at ha
  rw [capacity,M.group_first] at h₁
  rw [capacity,M.group_third o] at h₃
  rw [capacity,M.group_fifth o,M.br_G i (ht.coord i) h.star] at h₅
  have hq : (∑ b ∈ Prefix.third i j l, z b) ≤ M.qi i := h₃.trans (M.br_zero _ _ _)
  obtain ⟨hg,hw⟩ := le_min_iff.mp h₅
  rw [o.sum,add_min]
  unfold grant
  apply le_min
  · linarith only [ha,hq,hw,h₁.trans (M.br_zero _ _ _),(Prefix.totals o z).2.2.1]
  · linarith only [ha,h₃,M.br_Hi_le ht u i,hg,h₁.trans (M.br_zero _ _ _),
      (Prefix.totals o z).2.2.1]

end ThreeSensors.Model

end
