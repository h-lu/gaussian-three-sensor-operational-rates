module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Dist
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Target subspaces and operational rates for three Gaussian sensors

Haibo Lu, 55-page edition 3d25fae1e3ecf0624cfe3658f4c9aa9ad211918f.
Only Theorems 2.5, 2.6 and 3.7. All three proofs are open.

Modified from Haibo Lu's Apache-2.0 formalization at 06ff37b1e91afcfd9ee11f4f2d25cb1fae5a2089.
Selected definitions through lowerCost are unchanged. Equation and definition numbers
in that part refer to the earlier edition. New material includes the coefficient
relation, both polyhedra, the two exception tests, Grassmann charts and all three targets.
See NOTICE, REUSE.md and STATEMENT-MAP.md.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory Filter Asymptotics Module
open scoped unitInterval ENNReal Topology

namespace ThreeSensors

/-- Sensors 1, 2, 3 in the paper have indices 0, 1, 2 here. -/
abbrev Sensor := Fin 3

/-- Real budgets, expected lengths and prices have one entry per sensor. -/
abbrev Triple := Sensor → ℝ

/-- Euclidean coordinates, also in dimension zero. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The ambient direct sum W of the three reading spaces. -/
abbrev Readings (m : Sensor → ℕ) := (i : Sensor) → Vec (m i)

/-- The observation law lives on its specified linear support X.
The target is defined on X itself. The assumptions are in Model.Valid. -/
structure Model where
  m : Sensor → ℕ
  s : ℕ
  X : Submodule ℝ (Readings m)
  F : X →ₗ[ℝ] Vec s
  μ : Measure X

/-- A finite binary string. Membership in a policy alphabet excludes the empty string. -/
abbrev Word := List Bool

/-- All subsets of the countable word space are measurable. -/
scoped instance wordMeasurable : MeasurableSpace Word := ⊤

/-- In particular singletons in the word space are measurable. -/
scoped instance wordSingleton : MeasurableSingletonClass Word := ⟨fun _ => trivial⟩

/-- Three encoder seeds and a separate decoder seed, all in the unit interval. -/
abbrev Seeds := (Sensor → I) × I

/-- The four seeds are independent uniforms. -/
def seedLaw : Measure Seeds :=
  (Measure.pi fun _ : Sensor => (volume : Measure I)).prod (volume : Measure I)

/-- The seven nonempty sensor subsets indexing the ordinary weights. -/
abbrev Block := {S : Finset Sensor // S.Nonempty}

namespace Model

variable (M : Model)

/-- The local reading projection restricted to X. -/
def reading (i : Sensor) : M.X →ₗ[ℝ] Vec (M.m i) :=
  (LinearMap.proj i).domRestrict M.X

/-- Section 2.1. A centered Gaussian probability of full support on X, with redundant
local and target coordinates removed. X may be a proper subspace of W. -/
def Valid : Prop :=
  IsGaussian M.μ ∧ M.μ.support = Set.univ ∧
  Integrable id M.μ ∧ (∫ x, x ∂M.μ) = 0 ∧
  (∀ i, Function.Surjective (M.reading i)) ∧ Function.Surjective M.F

/-- One simultaneous use of (2.1). Each local map sees only its own reading and seed.
The decoder sees only the three words and its own seed. Each alphabet is agreed
before observing the sample. All maps are jointly measurable in their arguments. -/
structure Policy where
  alphabet : Sensor → Set Word
  prefixFree : ∀ i, IsPrefixFree (alphabet i)
  nonemptyWords : ∀ i, [] ∉ alphabet i
  send : (i : Sensor) → Vec (M.m i) × I → Word
  send_measurable : ∀ i, Measurable (send i)
  send_mem : ∀ i x, send i x ∈ alphabet i
  decode : (Sensor → Word) × I → Vec M.s
  decode_measurable : Measurable decode

/-- A single supported input together with the private randomness. -/
abbrev Trial := M.X × Seeds

/-- Product with the joint observation law makes the seeds independent of the sample. -/
def law : Measure M.Trial := M.μ.prod seedLaw

/-- The three separate messages produced in one trial. -/
def messages (c : M.Policy) (ω : M.Trial) (i : Sensor) : Word :=
  c.send i (M.reading i ω.1, ω.2.1 i)

/-- The realized word length in bits. -/
def bits (c : M.Policy) (i : Sensor) (ω : M.Trial) : ℝ :=
  (M.messages c ω i).length

/-- The required finiteness of all three means, including at zero prices. -/
def FiniteLengths (c : M.Policy) : Prop := ∀ i, Integrable (M.bits c i) M.law

/-- Rᵢ, used only on policies with integrable lengths. -/
def lengths (c : M.Policy) (i : Sensor) : ℝ := ∫ ω, M.bits c i ω ∂M.law

/-- Euclidean reconstruction error on the original, unrounded target. -/
def error (c : M.Policy) (ω : M.Trial) : ℝ :=
  ‖c.decode (M.messages c ω, ω.2.2) - M.F ω.1‖

/-- Definition 2.1. Integrability prevents the default integral of a divergent loss. -/
def MSE (b : ℝ) (c : M.Policy) : Prop :=
  Integrable (fun ω => M.error c ω ^ 2) M.law ∧
  (∫ ω, M.error c ω ^ 2 ∂M.law) ≤ (2 : ℝ) ^ (-2 * b)

/-- The almost sure error variant under the full joint law. -/
def AlmostSure (b : ℝ) (c : M.Policy) : Prop :=
  ∀ᵐ ω ∂M.law, M.error c ω ≤ (2 : ℝ) ^ (-b)

/-- All three encoders and the decoder ignore their seeds at every input. -/
def Deterministic (c : M.Policy) : Prop :=
  (∀ i x u v, c.send i (x, u) = c.send i (x, v)) ∧
  (∀ w u v, c.decode (w, u) = c.decode (w, v))

/-- The deterministic construction must work at every point of X, even in null cells. -/
def Uniform (b : ℝ) (c : M.Policy) : Prop :=
  M.Deterministic c ∧ ∀ x : M.X, ∀ u : Seeds, M.error c (x, u) ≤ (2 : ℝ) ^ (-b)

/-- The one-sided rates (2.2) along b. A common policy meets all three bounds
at each required precision, and can have its own alphabets. -/
def Along (criterion : ℝ → M.Policy → Prop) (a : Triple)
    {ι : Type} (l : Filter ι) (b : ι → ℝ) : Prop :=
  ∃ h : Sensor → ι → ℝ, (∀ i, h i =o[l] b) ∧
    ∀ᶠ n in l, ∃ c : M.Policy, M.FiniteLengths c ∧ criterion (b n) c ∧
      ∀ i, M.lengths c i ≤ a i * b n + h i n

/-- Policies at every sufficiently large real precision. -/
def full (criterion : ℝ → M.Policy → Prop) : Set Triple :=
  {a | 0 ≤ a ∧ M.Along criterion a atTop (id : ℝ → ℝ)}

/-- Policies along some sequence of real precisions tending to infinity. -/
def sequential (criterion : ℝ → M.Policy → Prop) : Set Triple :=
  {a | 0 ≤ a ∧ ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧ M.Along criterion a atTop b}

/-- X_S consists of the supported variations that vanish outside S. -/
def variations (S : Finset Sensor) : Submodule ℝ M.X :=
  ⨅ i ∉ S, LinearMap.ker (M.reading i)

/-- The real dimension of the target variation on a cut. -/
def cutRank (S : Finset Sensor) : ℕ := finrank ℝ ((M.variations S).map M.F)

/-- All seven nonempty cut bounds, with the vacuous empty cut of Definition 2.1. -/
def cuts : Set Triple :=
  {a | ∀ S : Finset Sensor, (M.cutRank S : ℝ) ≤ ∑ i ∈ S, a i}

/-- The graph as a subspace of the full observation and target product. -/
def graph : Submodule ℝ (Readings M.m × Vec M.s) :=
  LinearMap.range (M.X.subtype.prod M.F)

/-- Canonical space P of independent equations in (2.6). -/
abbrev EquationSpace := (Readings M.m × Vec M.s) ⧸ M.graph

/-- A x is the class of (x,0) modulo the graph. -/
def A : Readings M.m →ₗ[ℝ] M.EquationSpace :=
  M.graph.mkQ.comp (LinearMap.inl ℝ _ _)

/-- B v is the class of (0,-v), so A x = B v means (x,v) is in the graph. -/
def B : Vec M.s →ₗ[ℝ] M.EquationSpace :=
  -(M.graph.mkQ.comp (LinearMap.inr ℝ _ _))

/-- D projects P modulo the target image. -/
def D : M.EquationSpace →ₗ[ℝ] M.EquationSpace ⧸ LinearMap.range M.B :=
  (LinearMap.range M.B).mkQ

/-- Uᵢ is the image of the ith block of A, with the other readings set to zero. -/
def U (i : Sensor) : Submodule ℝ M.EquationSpace :=
  LinearMap.range (M.A.comp (LinearMap.single ℝ (fun j => Vec (M.m j)) i))

/-- L_S, the entire common image of the sensors in S. -/
def common (S : Block) : Submodule ℝ M.EquationSpace :=
  ⨅ i ∈ S.val, M.U i

/-- L_* supplies x, y and x+y at the three sensors in that order. -/
def mixedPairs : Set (M.EquationSpace × M.EquationSpace) :=
  {p | p.1 ∈ M.U 0 ∧ p.2 ∈ M.U 1 ∧ p.1 + p.2 ∈ M.U 2}

/-- L_*(E). Coefficients range over a rational subspace, the output span is real. -/
def mixed (E : Submodule ℚ (ℚ × ℚ)) : Submodule ℝ M.EquationSpace :=
  Submodule.span ℝ {v | ∃ c ∈ E, ∃ p ∈ M.mixedPairs,
    v = (c.1 : ℝ) • p.1 + (c.2 : ℝ) • p.2}

/-- The right side of (2.9), with the sum taken before projection by D. -/
def quotientRank (J : Finset Block) (E : Submodule ℚ (ℚ × ℚ)) : ℕ :=
  finrank ℝ ((M.mixed E ⊔ ⨆ S ∈ J, M.common S).map M.D)

/-- Definition 2.3. The same seven z_S and one z_* must satisfy all demands
and all rank tests, including the empty collection, E=0, every rational line
(in particular the vertical one) and the full plane. -/
def program : Set Triple :=
  {a | 0 ≤ a ∧ ∃ (z : Block → ℝ) (star : ℝ), 0 ≤ z ∧ 0 ≤ star ∧
    (∀ i, (finrank ℝ (M.U i) : ℝ) - a i ≤
      star + ∑ S : Block, if i ∈ S.val then z S else 0) ∧
    ∀ (J : Finset Block) (E : Submodule ℚ (ℚ × ℚ)),
      (finrank ℚ E : ℝ) * star + ∑ S ∈ J, z S ≤ (M.quotientRank J E : ℝ)}

end Model

/-- Weighted sum pᵀa in real coordinates. -/
def cost (p a : Triple) : ℝ := ∑ i, p i * a i

namespace Model

variable (M : Model)

/-- L_b(p) for p ≥ 0. Extended nonnegative reals give an empty infimum value of ∞.
Only the error and finite expected lengths constrain the policies. -/
def operationalCost (p : Triple) (b : ℝ) : ℝ≥0∞ :=
  ⨅ c : M.Policy, ⨅ _ : M.FiniteLengths c ∧ M.MSE b c,
    ENNReal.ofReal (cost p (M.lengths c))

/-- L_b(p)/b, used only at positive precisions in the limit at +∞. -/
def normalizedCost (p : Triple) (b : ℝ) : ℝ≥0∞ :=
  M.operationalCost p b / ENNReal.ofReal b

/-- The lower limit over all real precisions. -/
def lowerCost (p : Triple) : ℝ≥0∞ := liminf (M.normalizedCost p) atTop

/-- Infimum of expected cost with the almost sure error requirement, including private seeds. -/
def uniformCost (p : Triple) (b : ℝ) : ℝ≥0∞ :=
  ⨅ c : M.Policy, ⨅ _ : M.FiniteLengths c ∧ M.AlmostSure b c,
    ENNReal.ofReal (cost p (M.lengths c))

/-! ## The spaces of Definition 2.3 and the two parameters of Definition 2.4 -/

/-- Target variations supported on I. -/
def S (indices : Finset Sensor) : Submodule ℝ (Vec M.s) := (M.variations indices).map M.F

/-- K in sensor order perm. Inputs for (1,0) and (0,1) vanish at the second and first
positions respectively and have the same third reading. Their linear combinations
are exactly the scalar cycles. Both coefficients come from the same pair of inputs. -/
def K (perm : Equiv.Perm Sensor) : Submodule ℝ (Vec M.s × Vec M.s) :=
  let left := M.variations {perm 0, perm 2}
  let right := M.variations {perm 1, perm 2}
  let difference := (M.reading (perm 2)).comp
    (LinearMap.fst ℝ M.X M.X - LinearMap.snd ℝ M.X M.X)
  (left.prod right ⊓ difference.ker).map (M.F.prodMap M.F)

/-- Z at [s:t] after relabeling the readings by perm. Used only for nonzero pairs. -/
def orderZ (perm : Equiv.Perm Sensor) (s t : ℝ) : Submodule ℝ (Vec M.s) :=
  let idT : Vec M.s →ₗ[ℝ] Vec M.s := LinearMap.id
  (M.K perm).comap ((s • idT).prod (t • idT))

/-- The projective fiber in the original sensor order. -/
def Z (s t : ℝ) : Submodule ℝ (Vec M.s) := M.orderZ 1 s t

/-- Z₁, Z₂, Z₃, with indices 0, 1, 2. -/
def coordZ (i : Sensor) : Submodule ℝ (Vec M.s) :=
  if i = 0 then M.Z 1 0 else if i = 1 then M.Z 0 1 else M.Z 1 1

/-- The common private target space. -/
def P₀ := M.S {0} ⊓ M.S {1} ⊓ M.S {2}

/-- The common part of the first two coefficient fibers. -/
def J := M.Z 1 0 ⊓ M.Z 0 1

/-- Target changes attainable from every pair of sensors. -/
def C := M.S {0, 1} ⊓ M.S {0, 2} ⊓ M.S {1, 2}

/-- Dimension of the common private target space. -/
def τ : ℕ := finrank ℝ M.P₀

/-- Dimension c of the common pair space. -/
def cDim : ℕ := finrank ℝ M.C

/-- Dimension f of the common coefficient space. -/
def fDim : ℕ := finrank ℝ M.J

/-- Multiplicity μ at [s:t]. Intersect with C even at coordinate points. -/
def μAt (s t : ℝ) : ℕ := finrank ℝ ↥(M.C ⊓ M.Z s t)

/-- Outer parameter, using real division also for odd c + f. -/
def mOut : ℝ :=
  max (((M.cDim : ℝ) + M.fDim) / 2)
    (max (M.μAt 1 0 : ℝ) (max (M.μAt 0 1 : ℝ) (M.μAt 1 1 : ℝ)))

/-- Inner parameter. The vertical point is included in mOut. The natural-number
multiplicities on the nonempty rational chart are bounded by the target dimension. -/
def mIn : ℝ :=
  max M.mOut (sSup (Set.range fun q : ℚ => M.μAt 1 q) : ℕ)

/-- A rational noncoordinate strict majority. -/
def Exception (q : ℚ) : Prop :=
  q ≠ 0 ∧ q ≠ 1 ∧ M.cDim + M.fDim < 2 * M.μAt 1 q

/-- The possible obstruction to a bounded upper price remainder. -/
def irrationalMajority : Prop :=
  ∃ t : ℝ, (∀ q : ℚ, (q : ℝ) ≠ t) ∧ M.cDim + M.fDim < 2 * M.μAt 1 t

/-! ## Table 1 and its prices -/

/-- The singleton row. -/
def b100 (i : Sensor) : ℝ := M.cutRank {i}

/-- The strengthened pair row. -/
def b110 (i j : Sensor) : ℝ :=
  (M.cutRank {i, j} : ℝ) + finrank ℝ ↥(M.S {i} ⊓ M.S {j})

/-- The doubled row. Its second branch uses the entire coordinate fiber Zᵢ. -/
def b211 (i j l : Sensor) : ℝ :=
  (M.s : ℝ) + M.τ +
    max ((finrank ℝ ↥(M.S {i, j} ⊓ M.S {i, l}) : ℝ) + finrank ℝ ↥(M.S {i} ⊓ M.J))
        ((finrank ℝ ↥(M.coordZ i) : ℝ) + finrank ℝ ↥(M.S {i} ⊓ M.C))

/-- Total threshold at parameter m. -/
def b111 (m : ℝ) : ℝ := (M.s : ℝ) + M.τ + m

/-- The ten inequalities, with each row tested in all orders. -/
def poly (m : ℝ) : Set Triple :=
  {a | ∀ perm : Equiv.Perm Sensor,
    let i := perm 0
    let j := perm 1
    let l := perm 2
    M.b100 i ≤ a i ∧ M.b110 i j ≤ a i + a j ∧
    M.b211 i j l ≤ (∑ v, a v) + a i ∧ M.b111 m ≤ ∑ v, a v}

/-- The outer polyhedron. -/
def outer : Set Triple := M.poly M.mOut

/-- The inner polyhedron, defined independently of the older program. -/
def inner : Set Triple := M.poly M.mIn

/-- Decreasing price order, allowing ties. -/
def decreasing (p : Triple) (perm : Equiv.Perm Sensor) : Prop :=
  p (perm 1) ≤ p (perm 0) ∧ p (perm 2) ≤ p (perm 1)

/-- The coefficient α of the total in the price formula. -/
def alpha (p : Triple) : ℝ := max ((∑ i, p i) - 2 * max (p 0) (max (p 1) (p 2))) 0

/-- C_m(p) in any decreasing order perm. -/
def price (m : ℝ) (p : Triple) (perm : Equiv.Perm Sensor) : ℝ :=
  let i := perm 0
  let j := perm 1
  let l := perm 2
  max (p i - p j - p l) 0 * M.b100 i +
    (p j - p l) * M.b110 i j +
    min (p l) (p i - p j) * M.b211 i j l +
    max (p j + p l - p i) 0 * M.b111 m

/-- The two actual infima at fixed nonnegative prices. Constants may depend on the
model and prices. The lower bound is uniform over policies by the infimum definition.
The absolute value gives a nonnegative upper remainder before conversion to extended reals. -/
def costBounds (p : Triple) (perm : Equiv.Perm Sensor) : Prop :=
  (∀ b : ℝ, 0 ≤ b → M.operationalCost p b ≤ M.uniformCost p b ∧ M.uniformCost p b < ⊤) ∧
  ∃ (B : ℝ) (u : ℝ → ℝ), 0 ≤ B ∧ u =o[atTop] (id : ℝ → ℝ) ∧
    (¬ M.irrationalMajority → ∀ᶠ b in atTop, |u b| ≤ B) ∧
    ∀ᶠ b : ℝ in atTop,
      ENNReal.ofReal (b * M.price M.mOut p perm - B) ≤ M.operationalCost p b ∧
      M.uniformCost p b ≤ ENNReal.ofReal (b * M.price M.mIn p perm + |u b|)

/-- Equality of each of the four operational regions with P. -/
def allEqual (P : Set Triple) : Prop :=
  M.full M.MSE = P ∧ M.sequential M.MSE = P ∧
  M.full M.AlmostSure = P ∧ M.sequential M.AlmostSure = P

/-- Equality with the inner set after intersection with E, for each error and limit. -/
def agreeOn (E : Set Triple) : Prop :=
  M.full M.MSE ∩ E = M.inner ∩ E ∧ M.sequential M.MSE ∩ E = M.inner ∩ E ∧
  M.full M.AlmostSure ∩ E = M.inner ∩ E ∧ M.sequential M.AlmostSure ∩ E = M.inner ∩ E

/-- The whole topological boundary, and explicitly every convex proper face of P. -/
def boundaryExact (P : Set Triple) : Prop :=
  M.agreeOn (frontier P) ∧
  ∀ H : Set Triple, Convex ℝ H → IsExtreme ℝ P H → H ≠ P → M.agreeOn H

end Model

/-- Theorem 2.5 (th:rates), p. 7. The inner test, the full operational inclusions,
two realized minima, cost bounds, strict price gap and both boundary equalities. -/
theorem theorem_2_5 :
    ∀ M : Model, M.Valid →
      (M.inner ⊆ M.full M.AlmostSure ∧
       M.full M.AlmostSure ⊆ M.full M.MSE ∧
       M.full M.MSE ⊆ M.sequential M.MSE ∧ M.sequential M.MSE ⊆ M.outer ∧
       M.full M.AlmostSure ⊆ M.sequential M.AlmostSure ∧
       M.sequential M.AlmostSure ⊆ M.sequential M.MSE ∧
       M.inner ⊆ M.full M.Uniform ∧ M.inner = M.program) ∧
      (∀ p : Triple, 0 ≤ p → ∀ perm, Model.decreasing p perm →
        IsLeast (cost p '' M.outer) (M.price M.mOut p perm) ∧
        IsLeast (cost p '' M.inner) (M.price M.mIn p perm) ∧ M.costBounds p perm) ∧
      ((¬ ∃ q, M.Exception q) → M.allEqual M.outer) ∧
      ((∃ q, M.Exception q) →
        M.full M.MSE ⊂ M.outer ∧ M.sequential M.MSE ⊂ M.outer ∧
        M.full M.AlmostSure ⊂ M.outer ∧ M.sequential M.AlmostSure ⊂ M.outer ∧
        ∀ p : Triple, 0 ≤ p → 0 < Model.alpha p → ∀ perm, Model.decreasing p perm →
          ENNReal.ofReal (M.price M.mOut p perm) < M.lowerCost p) ∧
      M.boundaryExact M.outer ∧ M.boundaryExact M.cuts := by
  sorry

/-! ## Splitting and the harmonic test -/

/-- The harmonic orbit of −1. -/
def harmonic (q : ℚ) : Prop := q = -1 ∨ q = 1 / 2 ∨ q = 2

/-- In paper indices the orders for 2 and 1/2 are (3,2,1) and (3,1,2).
Signs and nonzero factors are absorbed into the local cycle vectors. -/
def harmonicOrder (q : ℚ) : Equiv.Perm Sensor :=
  if q = 2 then Equiv.swap 0 2 else if q = 1 / 2 then Equiv.swap 0 2 * Equiv.swap 1 2 else 1

namespace Model

variable (M : Model)

/-- D at the original rational coefficient, the image of the whole relation. -/
def differenceSpace (q : ℚ) : Submodule ℝ (Vec M.s) :=
  (M.K 1).map (LinearMap.snd ℝ _ _ - (q : ℝ) • LinearMap.fst ℝ _ _)

/-- Splitting rank r. A is the complete noncoordinate fiber. -/
def splitRank (q : ℚ) : ℕ :=
  finrank ℝ (M.Z 1 q) - finrank ℝ ↥(M.Z 1 q ⊓ M.differenceSpace q)

/-- The zero-sum triples of private changes in the given order. -/
def privateRelations (perm : Equiv.Perm Sensor) : Submodule ℝ (Sensor → Vec M.s) :=
  let pr : Sensor → ((Sensor → Vec M.s) →ₗ[ℝ] Vec M.s) := fun i => LinearMap.proj i
  (⨅ i, (M.S {perm i}).comap (pr i)) ⊓ LinearMap.ker (∑ i, pr i)

/-- P_s is the sum of the three projected subspaces. -/
def privateSpan (perm : Equiv.Perm Sensor) : Submodule ℝ (Vec M.s) :=
  ⨆ i : Sensor, (M.privateRelations perm).map (LinearMap.proj i)

/-- L₀ is the image of half the difference of the first two projections. -/
def halfDifference (perm : Equiv.Perm Sensor) : Submodule ℝ (Vec M.s) :=
  let pr : Sensor → ((Sensor → Vec M.s) →ₗ[ℝ] Vec M.s) := fun i => LinearMap.proj i
  (M.privateRelations perm).map ((1 / 2 : ℝ) • (pr 0 - pr 1))

/-- χ at a harmonic coefficient. Compute A and both quotient images after normalization.
Their dimensions are m₀ and j₀. Subtraction here is signed. -/
def chi (q : ℚ) : ℤ :=
  let perm := harmonicOrder q
  let fiber := M.orderZ perm 1 (-1)
  let m₀ := finrank ℝ (fiber.map (M.halfDifference perm).mkQ)
  let j₀ := finrank ℝ (fiber.map (M.privateSpan perm).mkQ)
  2 * (m₀ : ℤ) - j₀

/-- A strictly improved all-precision total with the given error criterion. -/
def beatsTotal (q : ℚ) (criterion : ℝ → M.Policy → Prop) : Prop :=
  ∃ a ∈ M.full criterion, (∑ i, a i) < (M.s : ℝ) + M.τ + finrank ℝ (M.Z 1 q)

/-- Logarithmic loss on the lower side and bounded overhead on the upper side.
The logarithm is in bits. -/
def harmonicBounds (p : Triple) (perm : Equiv.Perm Sensor) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ b : ℝ in atTop,
    ENNReal.ofReal (b * M.price M.mIn p perm - B * Real.logb 2 (2 + b)) ≤ M.operationalCost p b ∧
    M.operationalCost p b ≤ ENNReal.ofReal (b * M.price M.mIn p perm + B)

end Model

/-- Theorem 2.6 (th:threshold), p. 7. Only the uniform criterion is an equivalence.
The two MSE rank tests are separate sufficient conditions. -/
theorem theorem_2_6 :
    ∀ M : Model, M.Valid → ∀ q : ℚ, M.Exception q →
      ((M.full M.AlmostSure = M.inner ∧ M.sequential M.AlmostSure = M.inner) ↔ harmonic q) ∧
      (¬ harmonic q → M.beatsTotal q M.AlmostSure) ∧
      (harmonic q → M.chi q ≤ 8 →
        M.allEqual M.inner ∧
        ∀ p : Triple, 0 ≤ p → ∀ perm, Model.decreasing p perm → M.harmonicBounds p perm) ∧
      (harmonic q → 6000 ≤ M.splitRank q → M.beatsTotal q M.MSE) := by
  sorry

/-! ## Fixed observations, row spaces and smooth graph charts -/

/-- The size of the gap at a given target, in the units of Theorem 3.7. -/
def Model.gap (M : Model) : ℝ := 2 * (M.mIn - M.mOut)

/-- Fixed joint law and support before choosing a target. -/
structure Observations where
  m : Sensor → ℕ
  X : Submodule ℝ (Readings m)
  μ : Measure X

/-- Matrix entries in a chart for graphs of linear maps from k to d coordinates.
The measure is ordinary product Lebesgue measure, including the zero-dimensional case. -/
abbrev ChartCoords (k d : ℕ) := Fin d × Fin k → ℝ

/-- The linear map with the specified matrix entries. -/
def chartMap {k d : ℕ} (x : ChartCoords k d) : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun j => ∑ i, x (j, i) • (LinearMap.proj i : (Fin k → ℝ) →ₗ[ℝ] ℝ)

namespace Observations

variable (O : Observations)

/-- The ith observation on the support. -/
def reading (i : Sensor) : O.X →ₗ[ℝ] Vec (O.m i) := (LinearMap.proj i).domRestrict O.X

/-- Exactly the observation assumptions of Model.Valid, independent of the target. -/
def Valid : Prop :=
  IsGaussian O.μ ∧ O.μ.support = Set.univ ∧
  Integrable id O.μ ∧ (∫ x, x ∂O.μ) = 0 ∧ ∀ i, Function.Surjective (O.reading i)

/-- The model obtained by choosing a linear target of output dimension k. -/
def model {k : ℕ} (F : O.X →ₗ[ℝ] Vec k) : Model := ⟨O.m, k, O.X, F, O.μ⟩

/-- Dimension of the support. -/
def n := finrank ℝ O.X

/-- Target row space in the dual of the support. -/
def row {k : ℕ} (F : O.X →ₗ[ℝ] Vec k) : Submodule ℝ (Dual ℝ O.X) :=
  LinearMap.range F.dualMap

/-- Forms available at sensor i. -/
def forms (i : Sensor) : Submodule ℝ (Dual ℝ O.X) := O.row (O.reading i)

/-- B_rep, the span of all forms shared by at least two sensors. -/
def repeated :=
  (O.forms 0 ⊓ O.forms 1) ⊔ (O.forms 0 ⊓ O.forms 2) ⊔ (O.forms 1 ⊓ O.forms 2)

/-- Private dimension at i, the codimension of the sum at the other sensors. -/
def ρ (i : Sensor) : ℕ := O.n - finrank ℝ ↥(⨆ j ≠ i, O.forms j)

/-- The intrinsic number of scalar cycles from the three-subspace decomposition. -/
def cycles : ℕ := (O.n - finrank ℝ O.repeated - ∑ i, O.ρ i) / 2

/-- Dimension g in the codimension bound. -/
def g : ℕ := finrank ℝ O.repeated + O.cycles

/-- Choice of a splitting with bases for the graph chart on the k-planes of X*. -/
abbrev Splitting (k : ℕ) :=
  ((Fin k → ℝ) × (Fin (O.n - k) → ℝ)) ≃ₗ[ℝ] Dual ℝ O.X

/-- Inverse graph chart. Each matrix gives the graph in the chosen coordinates. -/
def plane (k : ℕ) (e : O.Splitting k) (x : ChartCoords k (O.n - k)) :
    Submodule ℝ (Dual ℝ O.X) :=
  (chartMap x).graph.map e.toLinearMap

open scoped ContDiff

/-- Embedded smooth submanifold of the Grassmannian of k-planes, of codimension c.
Near every member, in a graph chart, a smooth change of coordinates with smooth
inverse takes precisely the indicated set to a linear slice of that codimension. -/
def SmoothStratum (k c : ℕ) (S : Set (Submodule ℝ (Dual ℝ O.X))) : Prop :=
  c ≤ k * (O.n - k) ∧
  ∀ P ∈ S, finrank ℝ P = k ∧
    ∃ (e : O.Splitting k) (x : ChartCoords k (O.n - k)), O.plane k e x = P ∧
      ∃ (f : OpenPartialHomeomorph (ChartCoords k (O.n - k)) (ChartCoords k (O.n - k)))
        (V : Submodule ℝ (ChartCoords k (O.n - k))),
        x ∈ f.source ∧ ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target ∧
        finrank ℝ V + c = k * (O.n - k) ∧
        ∀ y ∈ f.source, O.plane k e y ∈ S ↔ f y ∈ V

/-- All attainable gap values at rank k, for the fixed observations. -/
def gaps (k : ℕ) : Set ℝ :=
  {a | ∃ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F ∧ (O.model F).gap = a}

end Observations

/-- Theorem 3.7 (th:fixedreadings), p. 12. Exact range, prescribed rational slope,
countable smooth cover with quantitative codimension and chartwise almost-everywhere
equality for every representative of the row space. -/
theorem theorem_3_7 :
    ∀ O : Observations, O.Valid → ∀ k : ℕ, k ≤ O.n →
      let upper := min O.cycles (min k (O.n - k))
      O.gaps k = (fun h : ℕ => (h : ℝ)) '' Set.Iic upper ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ upper → ∀ q : ℚ, q ≠ 0 → q ≠ 1 →
        ∃ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F ∧
          (O.model F).gap = h ∧ (O.model F).Exception q) ∧
      (∀ h₀ : ℕ, 1 ≤ h₀ →
        ∃ family : Set (Set (Submodule ℝ (Dual ℝ O.X))), family.Countable ∧
          (∀ S ∈ family, ∃ c : ℕ, h₀ * (h₀ + Nat.dist (O.n - k) O.g) ≤ c ∧
            O.SmoothStratum k c S) ∧
          ∀ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F →
            (h₀ : ℝ) ≤ (O.model F).gap → O.row F ∈ ⋃₀ family) ∧
      ∀ e : O.Splitting k, ∀ᵐ x ∂(volume : Measure (ChartCoords k (O.n - k))),
        ∀ F : O.X →ₗ[ℝ] Vec k, Function.Surjective F → O.row F = O.plane k e x →
          (O.model F).allEqual (O.model F).outer := by
  sorry

end ThreeSensors

end
