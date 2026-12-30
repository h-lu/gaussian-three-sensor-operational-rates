module

public import Rates.PosteriorSample

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.FiniteRun


open FD

variable {Ω : Type*} {M : Model} {q : ℚ} {i j l : Sensor}
  {C K J N : Ω → Type}
  [∀ t, Fintype (C t)] [∀ t, Fintype (K t)] [∀ t, Fintype (J t)] [∀ t, Fintype (N t)]
  [∀ t, Nonempty (C t)] [∀ t, Nonempty (K t)] [∀ t, Nonempty (J t)] [∀ t, Nonempty (N t)]
  {m : Ω → ℕ} {o : Order3 i j l} {R S T : M.FiniteRun Ω}
  {P : ∀ t, C t → Setoid (M.Change q (m t) i)}
  {Q : ∀ t, C t → Setoid (M.Change q (m t) j)}
  {W : ∀ t, C t → Setoid (M.Change q (m t) l)}

theorem coupled_saving (E : R.Layout (K:=K) o P Q) (F : S.Layout (K:=J) o.flip P W)
    (G : T.Layout (K:=N) o.rot Q W) (hq : M.Exception q) (hm : M.Valid)
    (hw : S.D.w = R.D.w) (hn : S.D.n = R.D.n) (hs : S.slack q i = R.slack q i)
    (hw' : T.D.w = R.D.w) (hn' : T.D.n = R.D.n) (hb' : T.D.scale = R.D.scale)
    (hj : T.SameLocal R j) (hl : T.SameLocal R l) {η : ℝ} (he : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ Allow R.D.w R.saving
      (fun t => D * R.slack q i t + η * R.slack q j t) := by
  obtain ⟨D,hD,h⟩ := Draw.compare_forms (M.Letter q) (coeff q j) (coeff q l) (M.coeff_ne hq l) he
  refine ⟨2*D,by positivity,?_⟩
  have hX := R.local_value o hq (E.local_sample hq)
  have hY := R.local_value o.swap hq (E.other_sample hq)
  have hZ := F.near_sample hq
  rw [hw,hn,hs] at hZ
  have hf := G.far_sample hq R hw' hb' hj hl
  have ht : T.offset q = R.offset q := by
    funext t
    rw [offset,offset,hb',ThreeSensors.Frame.fine,ThreeSensors.Frame.fine,hn']
  rw [hw',hn',ht] at hf
  have h₁ := ((E.near_sample hq).add hZ).mul D hD
  have h₂ := ((hY.sub hX).le.add (R.slack_nonneg q i)).mul η he.le
  refine (((((R.saving_le hq hm).add (hX.ge.add (R.slack_nonneg q i))).add hf).add h₁).add h₂).imp fun t => ?_
  have hr := avg_mono (fun c => h (hq.draw i (R.D.n t) (P t c)) (hq.draw j (R.D.n t) (Q t c))
    (hq.draw l (R.D.n t) (W t c)))
  simp only [avg_add,avg_sub,avg_mul] at hr
  rw [Pi.zero_apply]
  linarith


end ThreeSensors.Model.FiniteRun

end
