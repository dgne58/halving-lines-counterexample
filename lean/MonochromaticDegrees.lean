/-!
Bounds for the finite directed graphs in Section 4.1 of Cetina et al.
https://arxiv.org/html/1009.4736v2#S4.SS1

Vertices 0, …, 9 correspond to labels 10, …, 1 in the paper.
Each edge goes from i to j with i < j and has multiplicity 0 or 1.
-/

namespace MonochromaticDegrees

private def vertices : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def tailDegree (edge : Nat → Nat → Nat) (i : Nat) : Nat :=
  ((vertices.drop (i + 1)).map (edge i)).sum

def headDegree (edge : Nat → Nat → Nat) (i : Nat) : Nat :=
  ((vertices.take i).map (fun j => edge j i)).sum

def size (edge : Nat → Nat → Nat) : Nat := (vertices.map (tailDegree edge)).sum

def UnitEdges (edge : Nat → Nat → Nat) : Prop := ∀ i j, i < j → j < 10 → edge i j ≤ 1

def DegreeBound (edge : Nat → Nat → Nat) (k : Nat) : Prop :=
  ∀ i, i < 10 → tailDegree edge i ≤ k + headDegree edge i

/-- For k = 14, the central monochromatic digraph has at most twenty edges.
    The proof assigns the vertices weights (3,2,2,1,1,1,0,0,0,0). -/
theorem bound20 {e : Nat → Nat → Nat} (unit : UnitEdges e) (degrees : DegreeBound e 1) :
    size e ≤ 20 := by
  have d0 := degrees 0 (by decide)
  have d1 := degrees 1 (by decide)
  have d2 := degrees 2 (by decide)
  have d3 := degrees 3 (by decide)
  have d4 := degrees 4 (by decide)
  have d5 := degrees 5 (by decide)
  have c12 := unit 1 2 (by decide) (by decide)
  have c34 := unit 3 4 (by decide) (by decide)
  have c35 := unit 3 5 (by decide) (by decide)
  have c45 := unit 4 5 (by decide) (by decide)
  have c67 := unit 6 7 (by decide) (by decide)
  have c68 := unit 6 8 (by decide) (by decide)
  have c69 := unit 6 9 (by decide) (by decide)
  have c78 := unit 7 8 (by decide) (by decide)
  have c79 := unit 7 9 (by decide) (by decide)
  have c89 := unit 8 9 (by decide) (by decide)
  have budget : 3 * tailDegree e 0 + 2 * tailDegree e 1 + 2 * tailDegree e 2 +
      tailDegree e 3 + tailDegree e 4 + tailDegree e 5 ≤
      10 + (3 * headDegree e 0 + 2 * headDegree e 1 + 2 * headDegree e 2 +
      headDegree e 3 + headDegree e 4 + headDegree e 5) := by omega
  have caps : e 1 2 + e 3 4 + e 3 5 + e 4 5 + e 6 7 + e 6 8 + e 6 9 + e 7 8 + e 7 9 + e 8 9 ≤ 10 := by omega
  have covering : size e + (3 * headDegree e 0 + 2 * headDegree e 1 + 2 * headDegree e 2 +
      headDegree e 3 + headDegree e 4 + headDegree e 5) ≤
      (3 * tailDegree e 0 + 2 * tailDegree e 1 + 2 * tailDegree e 2 +
      tailDegree e 3 + tailDegree e 4 + tailDegree e 5) +
      (e 1 2 + e 3 4 + e 3 5 + e 4 5 + e 6 7 + e 6 8 + e 6 9 + e 7 8 + e 7 9 + e 8 9) := by
    clear unit degrees d0 d1 d2 d3 d4 d5 c12 c34 c35 c45 c67 c68 c69 c78 c79 c89 budget caps
    simp [size, tailDegree, headDegree, vertices]
    omega
  clear unit degrees d0 d1 d2 d3 d4 d5 c12 c34 c35 c45 c67 c68 c69 c78 c79 c89
  omega

/-- Cut the graph between the four largest vertices and the remaining six.
    The bound keeps the count of the six possible edges within the first group. -/
private theorem cut33 {e : Nat → Nat → Nat} (unit : UnitEdges e) (degrees : DegreeBound e 3) :
    size e ≤ 27 + (e 0 1 + e 0 2 + e 0 3 + e 1 2 + e 1 3 + e 2 3) := by
  have d0 := degrees 0 (by decide)
  have d1 := degrees 1 (by decide)
  have d2 := degrees 2 (by decide)
  have d3 := degrees 3 (by decide)
  have c45 := unit 4 5 (by decide) (by decide)
  have c46 := unit 4 6 (by decide) (by decide)
  have c47 := unit 4 7 (by decide) (by decide)
  have c48 := unit 4 8 (by decide) (by decide)
  have c49 := unit 4 9 (by decide) (by decide)
  have c56 := unit 5 6 (by decide) (by decide)
  have c57 := unit 5 7 (by decide) (by decide)
  have c58 := unit 5 8 (by decide) (by decide)
  have c59 := unit 5 9 (by decide) (by decide)
  have c67 := unit 6 7 (by decide) (by decide)
  have c68 := unit 6 8 (by decide) (by decide)
  have c69 := unit 6 9 (by decide) (by decide)
  have c78 := unit 7 8 (by decide) (by decide)
  have c79 := unit 7 9 (by decide) (by decide)
  have c89 := unit 8 9 (by decide) (by decide)
  have budget : tailDegree e 0 + tailDegree e 1 + tailDegree e 2 + tailDegree e 3 ≤
      12 + (headDegree e 0 + headDegree e 1 + headDegree e 2 + headDegree e 3) := by omega
  have caps : e 4 5 + e 4 6 + e 4 7 + e 4 8 + e 4 9 + e 5 6 + e 5 7 + e 5 8 + e 5 9 +
      e 6 7 + e 6 8 + e 6 9 + e 7 8 + e 7 9 + e 8 9 ≤ 15 := by omega
  have heads : headDegree e 0 + headDegree e 1 + headDegree e 2 + headDegree e 3 =
      e 0 1 + e 0 2 + e 0 3 + e 1 2 + e 1 3 + e 2 3 := by
    simp [headDegree, vertices]
    omega
  have splitSize : size e = (tailDegree e 0 + tailDegree e 1 + tailDegree e 2 + tailDegree e 3) +
      (e 4 5 + e 4 6 + e 4 7 + e 4 8 + e 4 9 + e 5 6 + e 5 7 + e 5 8 + e 5 9 +
      e 6 7 + e 6 8 + e 6 9 + e 7 8 + e 7 9 + e 8 9) := by
    simp [size, tailDegree, vertices]
    omega
  clear unit degrees d0 d1 d2 d3 c45 c46 c47 c48 c49 c56 c57 c58 c59 c67 c68 c69 c78 c79 c89
  omega

theorem bound33 {e : Nat → Nat → Nat} (unit : UnitEdges e) (degrees : DegreeBound e 3) :
    size e ≤ 33 := by
  have b := cut33 unit degrees
  have c01 := unit 0 1 (by decide) (by decide)
  have c02 := unit 0 2 (by decide) (by decide)
  have c03 := unit 0 3 (by decide) (by decide)
  have c12 := unit 1 2 (by decide) (by decide)
  have c13 := unit 1 3 (by decide) (by decide)
  have c23 := unit 2 3 (by decide) (by decide)
  omega

/-- Lemma 13. If the graph has 33 edges, all six edges among the four
    largest vertices must be present. -/
theorem largest_four_complete {e : Nat → Nat → Nat} (unit : UnitEdges e) (degrees : DegreeBound e 3)
    (exactly : size e = 33) :
    e 0 1 = 1 ∧ e 0 2 = 1 ∧ e 0 3 = 1 ∧ e 1 2 = 1 ∧ e 1 3 = 1 ∧ e 2 3 = 1 := by
  have b := cut33 unit degrees
  have c01 := unit 0 1 (by decide) (by decide)
  have c02 := unit 0 2 (by decide) (by decide)
  have c03 := unit 0 3 (by decide) (by decide)
  have c12 := unit 1 2 (by decide) (by decide)
  have c13 := unit 1 3 (by decide) (by decide)
  have c23 := unit 2 3 (by decide) (by decide)
  omega

#print axioms bound20
#print axioms bound33
#print axioms largest_four_complete

end MonochromaticDegrees
