# Target subspaces and operational rates for three Gaussian sensors

**Haibo Lu · Shanghai Institute of Technology**

[Read the preprint (55 pages)](Gaussian.pdf) · [LaTeX source](manuscript.tex) · [Source and reproduction archive](artifacts/Gaussian-source.zip) · [License](LICENSE.md)

[Zenodo (DOI 10.5281/zenodo.25779211)](https://doi.org/10.5281/zenodo.25779211) · [Hexagon preprint](https://hexagonmath.org/2612.12055v1)

## Problem and contributions

Three sensors separately observe components of one jointly Gaussian vector. Before communication the decoder is given no sample; each sensor sends a prefix word based on its local observation and permitted private randomness. The aim is to estimate a linear target $F(X)$ using expected lengths

$$
R_i\le a_i b+o(b),\qquad i=1,2,3,
$$

at root mean squared error $2^{-b}$ as $b\to\infty$. The model allows arbitrary real linear relations between sensor observations.

The paper derives ten outer inequalities, characterizes exactly when the attainable region equals the resulting outer polyhedron, and determines the attainable portions of every proper face even in the exceptional case. The obstruction is the occurrence of a nontrivial rational coefficient (other than zero or one) on more than half of a target quotient. It also gives exact criteria for equality with an earlier achievable polyhedron under almost-sure accuracy, and under mean squared error when the target rank or nullity is at most eight.

A higher-dimensional example gives two targets on the same observations with identical polyhedral bounds but different exactness properties. The [separate supplement](supplement/interior.pdf) exhibits a strict interior exclusion by rational arithmetic.

## Scope and open problem

**General interior membership in the rational exceptional case remains unresolved.** The boundary theorem is not a complete description of the interior. The communication is one-shot with separate prefix encoders, not an ordinary block-coding asymptotic. Independent local randomness is permitted, but shared randomness and feedback are not assumed. The introduction and bibliography compare the result with the prior cut bounds and eight-weight achievable program.

The paper combines finite-dimensional linear geometry, entropy bounds, explicit coding constructions and rational arithmetic. This preprint has not been Lean-formalized or externally peer reviewed.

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

## Citation

Haibo Lu, *Target subspaces and operational rates for three Gaussian sensors*, preprint, December 2026. Shanghai Institute of Technology. See the [license](LICENSE.md) and the AI-use statement in the [manuscript](Gaussian.pdf).
