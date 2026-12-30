module

public import Rates.ScaledTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model.TestBasis.Scale


open Cross FD Real
variable {M : Model} {σ : Equiv.Perm Sensor} {T : M.TestBasis σ} (D : T.Scale)


def readWords (σ : Equiv.Perm Sensor) (w : Words) (i : Sensor) :=
  ![w.1.1,w.1.2,w.2] (σ.symm i)

variable (c : M.Policy) (s : Seeds) (x : M.X) (n l : ℕ)

def tell (i : Sensor) (z : M.X) :=
  c.send (σ i) (M.reading (σ i) (x + ((2:ℝ)^n)⁻¹ • z),s.1 (σ i))

def play : Board (SideAt M σ l 0) (SideAt M σ l 1) (Piece M σ l 2)
    (M.mStar σ) (Height M) (M.remStar σ) where
  a := val
  b := val
  intA a := int_num a.1
  intB b := int_num b.1
  u := D.leftV
  v := D.rightV
  w := D.endV
  F a := tell (σ:=σ) c s x n 0 (T.L (val a) + T.privateLift 0 (num a.2))
  G b := tell (σ:=σ) c s x n 1 (T.R (val b) + T.privateLift 1 (num b.2))
  J j := tell (σ:=σ) c s x n 2 (T.R j.1 + T.privateLift 2 (num j.2))
  predict w := D.Q ((2:ℝ)^n • (c.decode (readWords σ w,s.2) - M.F x))
  tail := D.extra
  first := D.first_sep
  second := D.second_sep
  third := D.third_sep
  cross a b z a' b' z' := D.exchange_sep ((a,b),z) ((a',b'),z')
  distinguish a b z a' b' z' := by
    let p := ((a,b),z)
    let t := ((a',b'),z')
    have he := D.infer (diff p - diff t) (locals p - locals t)
    rw [← D.out_delta,map_sub D.extra] at he
    exact he

theorem filled_exists : ∃ g, ∀ c s x n l, (D.play c s x n l).Filled g := by
  obtain ⟨K,hk,h⟩ := upper_linear D.extra
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt (K*2) (by norm_num : (1:ℝ)<2)
  refine ⟨g,fun c s x n l => ⟨rfl,rfl,fun z => ?_⟩⟩
  change ‖D.extra z‖ * 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hg.le (norm_nonneg z),h z]

variable {l}
def trial (T : M.TestBasis σ) (s : Seeds) (x : M.X) (n : ℕ) (p : Index M σ l) : M.Trial :=
  (x + T.shifts n p,s)

theorem play_words (p : Index M σ l) :
    (D.play c s x n l).words p =
      let w := M.messages c (trial T s x n p)
      ((w (σ 0),w (σ 1)),w (σ 2)) := by
  simp only [Board.words,Board.sides,Board.entry,play,tell,messages,trial,shifts,map_add (M.reading _),
    map_smul (M.reading _),T.read_left,T.read_right,T.read_joint]

theorem play_unpack (p : Index M σ l) :
    readWords σ ((D.play c s x n l).words p) = M.messages c (trial T s x n p) := by
  rw [D.play_words]
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [readWords,Equiv.symm_apply_apply]
  fin_cases j <;> rfl

theorem play_delta (p : Index M σ l) :
    let G := D.play c s x n l
    G.output p - G.predict (G.words p) =
      D.Q ((2:ℝ)^n • (M.F (trial T s x n p).1 - c.decode (M.messages c (trial T s x n p),s.2))) := by
  change D.out p - D.Q ((2:ℝ)^n • (c.decode (readWords σ ((D.play c s x n l).words p),s.2) -
    M.F x)) = _
  rw [D.play_unpack,D.out_eq,← map_sub]
  apply congrArg D.Q
  simp only [trial,shifts,map_add,map_smul,smul_sub,smul_add,smul_inv_smul₀ (by positivity : (2:ℝ)^n ≠ 0)]
  abel

end ThreeSensors.Model.TestBasis.Scale

end
