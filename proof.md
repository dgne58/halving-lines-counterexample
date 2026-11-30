# A counterexample to the halving-lines conjecture

Aichholzer, García, Orden, and Ramos conjectured that every planar point set minimizing crossings in the straight-line drawing of the complete graph also maximizes halving lines. For 30 points, a halving line passes through two points and leaves 14 on each side. [Original conjecture, §4](https://arxiv.org/html/math/0608610#S4)

| Point set | Points | Crossing edge pairs | Halving lines |
|---|---:|---:|---:|
| Published coordinates | 30 | 9,726 | 69 |
| Integer coordinates from the search | 30 | 9,734 | 70 |

Cetina, Hernández-Vélez, Leaños, and Villalobos proved that 9,726 is the minimum for 30 points. The published set attains that minimum with 69 halving lines. The second set has 70, so the published set disproves the conjecture. [Proof of the crossing minimum](https://arxiv.org/abs/1009.4736) · [Published coordinates, Table 2](https://www.csun.edu/~sf70713/publications/geomdrawpreprint.pdf#page=4)

## Exact verification

Each line of a coordinate file contains one integer pair. For each pair of points \(a,b\) and each other point \(c\), the verifier computes

\[
D(a,b,c)=(b_x-a_x)(c_y-a_y)-(b_y-a_y)(c_x-a_x)
\]

The verifier checks that the points are distinct and every determinant is nonzero. It counts a pair as a halving line when 14 determinants are positive and 14 are negative. To count crossings, it tests the three segment pairings in every four-point subset. For a second count, it groups the edges by how many points lie on their smaller side.

The smallest absolute triangle determinant is 18 in the published set and 611,234,322 in the new set. Independent verifiers agreed on the crossing and halving counts. The coordinate preprint gives 9,726 crossings in the body and 9,776 in the Table 2 caption. Counting directly from the coordinates gives 9,726. [Coordinate preprint, Tables 1–2 and proof](https://www.csun.edu/~sf70713/publications/geomdrawpreprint.pdf#page=4)

Run this command from the repository root with Python 3.

```text
python verify.py data/published-30.txt data/counterexample-30.txt
```

The output lists all halving pairs in coordinate-file order, with point indices starting at zero. The repository includes a copy in `verification.jsonl`.

## Discovery and replay

Starting from the published coordinates, the randomized search picked a point and moved it along a ray. It sorted the events where the moving point crossed a line through two fixed points. At each event, it updated the counts for the three affected edges. The search rechecked each selected placement with integer coordinates.

Other searches ran in parallel. They tested simultaneous point moves, line arrangements for moving one point, projective transformations, and point insertions.

Worker 7 found the witness at zero-based iteration 1,753,442. By then, the eight workers had swept about 14.5 million rays in total. To replay worker 7 from the same seed, run these commands from the repository root with Go 1.22 or later.

```text
mkdir .replay
go run ./search/rays.go -threads 1 -first-worker 7 -seconds 0 -max-rays 1753443 -rng 2026113001 -seeds data/published-30.txt -out .replay
```

The worker writes `counterexample-worker-7.txt` and intermediate coordinate files to the output directory. On Windows amd64 with Go 1.27.1, the replay matched the stored coordinates byte for byte. The SHA-256 of `data/counterexample-30.txt` is `c52c6724b48f74a861f43ee0f9196afb1940c7858e7569df4f146d90553bb112`.
