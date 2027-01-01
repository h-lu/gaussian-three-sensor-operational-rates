# Target subspaces and operational rates for three Gaussian sensors

[![Lean formal verification](https://github.com/h-lu/gaussian-three-sensor-operational-rates/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/gaussian-three-sensor-operational-rates/actions/runs/52778929517)

**Formalization scope:** Theorems 2.5, 2.6 and 3.7: all three exact reviewed targets passed official verification; the full general attainable-region classification is not claimed. [official run](https://github.com/h-lu/gaussian-three-sensor-operational-rates/actions/runs/52778929517).

**Haibo Lu · Shanghai Institute of Technology**



[Read the preprint (55 pages)](Gaussian.pdf) · [LaTeX source](manuscript.tex) · [Source and reproduction archive](artifacts/Gaussian-source.zip) · [Paper license](PAPER-LICENSE.md)

[Zenodo (DOI 10.5281/zenodo.25779211)](https://doi.org/10.5281/zenodo.25779211) · [Hexagon preprint](https://hexagonmath.org/2612.12055v1)

## Problem and contributions

Three sensors separately observe components of one jointly Gaussian vector. Before communication the decoder is given no sample; each sensor sends a prefix word based on its local observation and permitted private randomness. The aim is to estimate a linear target $F(X)$ using expected lengths

$$
R_i\le a_i b+o(b),\qquad i=1,2,3,
$$

at root mean squared error $2^{-b}$ as $b\to\infty$. The model allows arbitrary real linear relations between sensor observations.

The paper derives ten outer inequalities, characterizes exactly when the attainable region equals the resulting outer polyhedron, and determines the attainable portions of every proper face even in the exceptional case. The obstruction is the occurrence of a nontrivial rational coefficient (other than zero or one) on more than half of a target quotient. It also characterizes equality with an earlier achievable polyhedron for the uniform almost-sure regimes, and gives separate sufficient conditions for equality and strict improvement under mean squared error.

A higher-dimensional example gives two targets on the same observations with identical polyhedral bounds but different exactness properties. The [separate supplement](supplement/interior.pdf) exhibits a strict interior exclusion by rational arithmetic.

## Scope and open problem

**General interior membership in the rational exceptional case remains unresolved.** The boundary theorem is not a complete description of the interior. The communication is one-shot with separate prefix encoders, not an ordinary block-coding asymptotic. Independent local randomness is permitted, but shared randomness and feedback are not assumed. The introduction and bibliography compare the result with the prior cut bounds and eight-weight achievable program.

The paper combines finite-dimensional linear geometry, entropy bounds, explicit coding constructions and rational arithmetic. The three principal theorem proofs are now available in Lean; see the formalization section below. The preprint has not been externally peer reviewed.

## Principal results and Lean scope

The Lean package preserves all three precise principal theorem statements, including both all-precision and sequence-based quantifiers, separate prefix encoders and private independent randomness.

### Theorem 2.5: operational regions and exact boundaries

Let $\mathcal P_{\mathrm{in}}$ and $\mathcal P_{\mathrm{out}}$ denote the inner and outer rate polyhedra. Write $\mathcal U$ for the uniform almost-sure region, $\mathcal R$ for the mean-square region and use subscript $\mathrm{seq}$ for their sequence versions. The sandwich and price results include

$$
\mathcal P_{\mathrm{in}}\subseteq\mathcal U\subseteq\mathcal R\subseteq\mathcal R_{\mathrm{seq}}\subseteq\mathcal P_{\mathrm{out}}.
$$

There is also the inclusion of $\mathcal U$ in $\mathcal U_{\mathrm{seq}}$, itself contained in $\mathcal R_{\mathrm{seq}}$. Each of the four regions has exactly the inner intersection on each of the outer and cut polyhedron boundaries. In the absence of a rational exception all four equal the outer polyhedron; in the exceptional case all are proper subsets, with a strict nonnegative-price lower bound for the strictly balanced prices specified in the paper.

### Theorem 2.6: the harmonic exception

At an exception the two uniform almost-sure regions equal the inner polyhedron if and only if the coefficient is harmonic. Every nonharmonic coefficient admits an all-precision uniform improvement. At a harmonic coefficient the condition $\chi\le8$ suffices for equality of all four regions with the inner polyhedron; the distinct rank condition $r\ge6000$ suffices for an all-precision mean-square improvement. These are sufficient conditions, not a complete mean-square characterization.

### Theorem 3.7: fixed readings and target geometry

For fixed readings and target rank $k$ the exact possible values of the gap are

$$
2(m_{\mathrm{in}}-m_{\mathrm{out}})=h,\qquad h=0,1,\ldots,\min(a_{\mathrm{cyc}},k,n-k).
$$

Every positive gap occurs at each prescribed rational noncoordinate coefficient. The targets with gap at least $h_0\ge1$ lie in a countable union of submanifolds of codimension at least

$$
h_0(h_0+|n-k-g|).
$$

In particular, almost every target of fixed rank has all four regions equal to the outer polyhedron. See the paper for the definitions of the cycle count, $g$, and the rank quantities.

### Machine-checked source

The [formalization guide](formalization/README.md) links the [unchanged comparison declarations](formalization/Challenge.lean), [independent Solution entry](formalization/Solution.lean), [exact theorem correspondence](formalization/STATEMENT-MAP.md) and [reused source inventory](formalization/REUSE-MODULES.tsv). Both independent statement audits and the local Lean checks of the three proof-side goals were completed. The package uses only the three standard axioms in its local proof-closure checks. The dynamic badge above reports the separately tracked official CI. No Palomar registration is asserted.

## Reproduction

```sh
python3 -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
bash build.sh
python3 -B tests/identities.py
python3 -B tests/classify.py
python3 -B supplement/interior.py
```

The separate supplement is preserved as supplied; it does not alter the main theorem proofs. Its exact integer/rational computation and the finite classification tests are available with the source.

## Citation and licenses

Haibo Lu, *Target subspaces and operational rates for three Gaussian sensors*, preprint, December 2026. Shanghai Institute of Technology. See the [paper license](PAPER-LICENSE.md) and the AI-use statement in the [manuscript](Gaussian.pdf). The original Lean code is Apache-2.0, with reused and third-party notices preserved; see the [license scope](LICENSE-SCOPE.md).
