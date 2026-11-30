# Thirty points with 70 halving lines

The published 30-point drawing attains the minimum of 9,726 crossings with 69 halving lines. A second drawing has 70 halving lines. This disproves the 2007 conjecture of Aichholzer, García, Orden, and Ramos that every crossing-minimal straight-line drawing of a complete graph also maximizes halving lines. [Original conjecture, §4](https://arxiv.org/html/math/0608610#S4) · [Proof of the crossing minimum](https://arxiv.org/abs/1009.4736)

A halving line passes through two points and leaves 14 of the other points on each side.

| 30-point drawing | Crossing edge pairs | Halving lines |
|---|---:|---:|
| [Published coordinates, Table 2](https://www.csun.edu/~sf70713/publications/geomdrawpreprint.pdf#page=4) | 9,726 | 69 |
| Coordinates from the search | 9,734 | 70 |

The second drawing puts the maximum for 30 points at 70 or higher.

## Verify the coordinates

From the repository root, run this command with Python 3.

```sh
python verify.py data/published-30.txt data/counterexample-30.txt
```

The verifier uses the Python standard library and exact integer arithmetic. It checks for duplicate points and collinear triples, lists the halving lines, and counts crossings two ways. [Proof note](proof.md) · [Verifier output](verification.jsonl)

## Build the Lean proofs

```sh
cd lean
lake build
```

Lean 4.36.0 checks both coordinate certificates, the crossing-count identity, and several lemmas from the lower-bound proof. The Lean proofs of the 9,726 lower bound and the disproof still require geometric premises. [Lean proof status](lean/README.md)

## Replay the search

The AI-assisted search moved one point at a time along a random ray. It checked placements between intersections with lines through two fixed points. To replay the winning worker, run these commands from the repository root with Go 1.22 or later.

```sh
mkdir .replay
go run ./search/rays.go -threads 1 -first-worker 7 -seconds 0 -max-rays 1753443 -rng 2026113001 -seeds data/published-30.txt -out .replay
python verify.py .replay/counterexample-worker-7.txt
```

The replay matched the stored coordinates byte for byte on Windows amd64 with Go 1.27.1. You can verify the stored coordinates without running the search.
