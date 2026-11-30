import CrossingIdentity

/-!
Exact certificate for the halving-lines counterexample with integer coordinates.

The last theorem assumes the 9,726 lower bound for 30 points. Cetina,
Hernández-Vélez, Leaños, and Villalobos proved that bound.
https://arxiv.org/abs/1009.4736
-/

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace HalvingLines

abbrev Point := CrossingIdentity.Point

/-- The orientation determinant equals twice the signed area of triangle `abc`. -/
abbrev orient := CrossingIdentity.orient

/-- An admissible list has `n` distinct points and every triple is noncollinear. -/
def Admissible (n : Nat) (points : List Point) : Prop :=
  points.length = n ∧ points.Nodup ∧ CrossingIdentity.badTriangles points = 0

abbrev halvingCount := CrossingIdentity.halvingCount

private def opposite (a b : Int) : Bool :=
  (decide (a < 0) && decide (0 < b)) || (decide (0 < a) && decide (b < 0))

/-- Use strict orientation signs to test whether `ab` and `cd` cross in
    their interiors. -/
def properCrossing (a b c d : Point) : Bool :=
  opposite (orient a b c) (orient a b d) &&
    opposite (orient c d a) (orient c d b)

abbrev crossingCount := CrossingIdentity.crossingCount

/-- Table 2 of Ábrego and Fernández-Merchant's `Geometric drawings of K_n with few crossings`
    gives the coordinates for this crossing-minimal drawing. -/
def publishedDrawing : List Point := [
  (9259, 16598), (9763, 16199), (9977, 16397), (10248, 16225),
  (10666, 16385), (12849, 16335), (18577, 16451), (10391, 16281),
  (28477, 16613), (15909, 16415), (9446, 15905), (9540, 16541),
  (9262, 16627), (9282, 16947), (8912, 17261), (7842, 19232),
  (5141, 23755), (9154, 17055), (0, 32394), (6820, 20921),
  (9949, 16415), (9355, 16177), (9419, 15893), (9146, 15771),
  (9075, 15320), (7921, 13407), (5206, 8451), (9121, 15603),
  (480, 0), (6432, 10637)]

/-- The search found this drawing with 70 halving lines. -/
def newDrawing : List Point := [
  (-15468406, 1245351), (-13828710, 44286), (-12360211, 250065),
  (-12663100, 94298), (-7429289, 395510), (-6249795, 358910),
  (7968471, 863656), (-12082539, 138814), (66947337, 2720032),
  (2813627, 706051), (-14578854, -882801), (-14491162, 972797),
  (-17382611, 4773880), (-15643326, 2665955), (-17053055, 4118416),
  (-21376410, 11759036), (-27098620, 21313291), (-16204966, 3306582),
  (-35566616, 35498284), (-22540769, 13606269), (-13286966, 654383),
  (-15010509, -6945), (-14972670, -1104034), (-15864415, -1582717),
  (-16693970, -4015741), (-19469824, -8129707), (-28797256, -24624241),
  (-15918021, -1767053), (-69474936, -95020963), (-24718922, -17650566)]

theorem published_admissible : Admissible 30 publishedDrawing := by
  unfold Admissible
  decide +kernel

theorem new_admissible : Admissible 30 newDrawing := by
  unfold Admissible
  decide +kernel

theorem published_halving : halvingCount publishedDrawing = 69 := by decide +kernel
theorem new_halving : halvingCount newDrawing = 70 := by decide +kernel
theorem published_crossings : crossingCount publishedDrawing = 9726 := by decide +kernel
theorem new_crossings : crossingCount newDrawing = 9734 := by decide +kernel

/-- The geometric conjecture restricted to drawings with integer coordinates. -/
def Conjecture : Prop :=
  ∀ (n : Nat) (p : List Point), Admissible n p →
    (∀ q, Admissible n q → crossingCount p ≤ crossingCount q) →
    ∀ q, Admissible n q → halvingCount q ≤ halvingCount p

/-- Refute the conjecture for integer coordinates. The theorem takes the
    published crossing lower bound as a hypothesis. -/
theorem refute
    (lowerBound : ∀ p, Admissible 30 p → 9726 ≤ crossingCount p) : ¬ Conjecture := by
  intro conjecture
  have minimum : ∀ q, Admissible 30 q → crossingCount publishedDrawing ≤ crossingCount q := by
    intro q valid
    rw [published_crossings]
    exact lowerBound q valid
  have maximal := conjecture 30 publishedDrawing published_admissible minimum newDrawing new_admissible
  rw [new_halving, published_halving] at maximal
  exact (by decide : ¬ ((70 : Nat) ≤ 69)) maximal

#print axioms published_admissible
#print axioms new_admissible
#print axioms published_halving
#print axioms new_halving
#print axioms published_crossings
#print axioms new_crossings
#print axioms refute

end HalvingLines

