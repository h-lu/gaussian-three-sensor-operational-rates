# Lean formalization of Theorems 2.5, 2.6 and 3.7

This is the proof source for the 55-page manuscript [Target subspaces and operational rates for three Gaussian sensors](../Gaussian.pdf). The independent comparator uses [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean). Challenge contains three deliberate comparison-side placeholders, not proof assumptions. The Solution environment does not import Challenge.

| Paper statement | Exact Lean declaration | Proof source |
|---|---|---|
| 2.5 | `ThreeSensors.theorem_2_5` | [Rates/Principal.lean](Rates/Principal.lean#L15) |
| 2.6 | `ThreeSensors.theorem_2_6` | [Solution.lean](Solution.lean#L17) |
| 3.7 | `ThreeSensors.theorem_3_7` | [Rates/Fixed.lean](Rates/Fixed.lean#L18) |

The [statement map](STATEMENT-MAP.md), [proof map](PROOF-MAP.tsv) and [module inventory](MODULES.tsv) locate the original formulas and supporting arguments. In the local proof check, all three target types match the audited comparison declarations, including the universe parameters. The proof-side closures use only `propext`, `Classical.choice` and `Quot.sound`. There are 214 new proof modules and 54 reused prior modules, with no imported old principal theorem. The two independent semantic reviews were of the statement and definitions, not independent kernel checks of the present proof. The top-level dynamic badge links to the separately tracked [official CI](https://github.com/h-lu/gaussian-three-sensor-operational-rates/actions/workflows/lean.yml).

## Reproduction

Use the [locked Lean toolchain](lean-toolchain) and the [pinned Lake dependency manifest](lake-manifest.json). From this directory:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Solution
```

All required project source modules are present here; the previous repository's cached objects are not required to build the source. The official [comparator configuration](comparator.json) selects precisely the three principal theorems, and [formalization.yaml](formalization.yaml) records the comparison scope and provenance. The core comparison and independent kernel checks are tracked separately by official CI; this publication is not a Palomar registration.

The original Lean code and the pinned reused code are Apache-2.0. See [NOTICE](NOTICE), [reuse provenance](REUSE.md), and [license scope](../LICENSE-SCOPE.md). The paper is unchanged and remains CC BY 4.0.
