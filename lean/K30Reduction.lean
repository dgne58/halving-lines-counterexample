import HalvingLines
import CrossingIdentity
import K30Arithmetic

/-! The K₃₀ lower bound implies the disproof from the coordinate certificate.
`GeometricLemmas` states the geometric premises needed for the lower bound. -/

namespace K30Reduction

abbrev Edges (p : List HalvingLines.Point) := CrossingIdentity.cumulativeEdges p

structure GeometricLemmas : Prop where
  gateBounds : ∀ p, HalvingLines.Admissible 30 p → K30Arithmetic.GateBounds (Edges p)
  middleGate : ∀ p, HalvingLines.Admissible 30 p → 2 * HalvingLines.halvingCount p + Edges p 12 ≤ 435
  tightHalving : ∀ p, HalvingLines.Admissible 30 p → K30Arithmetic.Tight (Edges p) →
    HalvingLines.halvingCount p ≤ 69

theorem lower_bound_from_geometry (geometry : GeometricLemmas) (p : List HalvingLines.Point)
    (admissible : HalvingLines.Admissible 30 p) : 9726 ≤ HalvingLines.crossingCount p := by
  obtain ⟨len, distinct, valid⟩ := admissible
  have identity := CrossingIdentity.identity_30 p len distinct valid
  have partition := CrossingIdentity.partition_30 p len distinct valid
  change HalvingLines.crossingCount p + 3045 = K30Arithmetic.firstGates (Edges p) + Edges p 13 at identity
  change Edges p 13 + HalvingLines.halvingCount p = 435 at partition
  exact K30Arithmetic.exact_lower_bound identity partition (geometry.gateBounds p ⟨len, distinct, valid⟩)
    (geometry.middleGate p ⟨len, distinct, valid⟩) (geometry.tightHalving p ⟨len, distinct, valid⟩)

theorem disproof_from_geometry (geometry : GeometricLemmas) : ¬ HalvingLines.Conjecture :=
  HalvingLines.refute (lower_bound_from_geometry geometry)

#print axioms lower_bound_from_geometry
#print axioms disproof_from_geometry

end K30Reduction
