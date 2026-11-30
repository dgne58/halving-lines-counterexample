# The K₃₀ lower-bound reduction in Lean

Lean checks the two 30-point coordinate certificates and several lemmas from the proof of the 9,726-crossing lower bound. The Lean disproof takes three geometric premises as arguments. Cetina, Hernández-Vélez, Leaños, and Villalobos proved the lower bound in the published paper. [Lower-bound proof](https://arxiv.org/html/1009.4736v2)

## Build

Run this command from this directory with Lean 4.36.0. Lean's bundled libraries provide all dependencies.

```sh
lake build
```

On the verification machine, the first build took about a minute, including the kernel checks for both coordinate certificates.

## What Lean checks

| Module | Contents |
|---|---|
| `HalvingLines.lean` | Both coordinate certificates and the disproof assuming the published crossing bound. |
| `CrossingIdentity.lean` | The four-point crossing identity and the double count by sides of lines. For 30 points, the weighted cumulative-edge identity and the partition into halving and non-halving lines. |
| `K30Arithmetic.lean` | The arithmetic for the bound of 9,723, the equality conditions below 9,727, and the bound of 9,726 given the geometric premises. |
| `MiddleGate.lean` | The swap bound for a cyclic list of middle blocks whose first and last blocks have the same pair. |
| `MonochromaticDegrees.lean` | The bounds of 20 and 33 edges for the ten-vertex directed graphs in §4.1 and the equality case in Lemma 13. |
| `BichromaticGates.lean` | The 15 bichromatic central swaps across three phases and the arithmetic that combines them with the three monochromatic counts. |
| `K30Reduction.lean` | The deduction of the 9,726 lower bound and the disproof from the geometric premises. |

Every theorem has a checked proof. The coordinate certificates have no axiom dependencies. The build log lists the standard axioms that the general counting theorems use.

## Remaining geometric proofs

`K30Reduction.GeometricLemmas` states the three premises for admissible 30-point drawings.

1. Prove the lower bounds on cumulative edge counts for \(k=0,\ldots,12\) by specializing Equation (1) to 30 points. [Cetina et al., §1](https://arxiv.org/html/1009.4736v2#S1)
2. Construct the allowable sweep for the coordinates. Relate its middle blocks and boundary swaps to the geometric edge counts. `MiddleGate.inequality_from_blocks` checks the block count. [Ábrego et al., Corollary 2](https://arxiv.org/html/1102.5065#S4)
3. Derive 3-decomposability from equality in the small-edge bounds and connect the monochromatic swaps to the directed graphs. The position restrictions and exclusions in Sections 4–5 then give at most 69 halving lines in the tight case. [Cetina et al., §§3–5](https://arxiv.org/html/1009.4736v2#S3)
