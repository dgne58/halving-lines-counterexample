/-!
Arithmetic for the rectilinear crossing number of K₃₀.
Cetina, Hernández-Vélez, Leaños, and Villalobos give the proof in Sections 4–5.
https://arxiv.org/html/1009.4736v2#S4
-/

namespace K30Arithmetic

/-- The weighted sum of the first thirteen cumulative k-edge counts. -/
def firstGates (e : Nat → Nat) : Nat :=
  27 * e 0 + 25 * e 1 + 23 * e 2 + 21 * e 3 + 19 * e 4 + 17 * e 5 +
    15 * e 6 + 13 * e 7 + 11 * e 8 + 9 * e 9 + 7 * e 10 + 5 * e 11 + 3 * e 12

/-- Equation (1) for k = 0, …, 12 when n = 30. -/
def minimumGates (k : Nat) : Nat :=
  3 * (((k + 2) * (k + 1)) / 2) + 3 * (((k + 2 - 10) * (k + 1 - 10)) / 2)

theorem firstGates_minimum : firstGates minimumGates = 12405 := by decide

/-- The published lower bound on cumulative edge counts before the two middle gates. -/
def GateBounds (e : Nat → Nat) : Prop :=
  ∀ k, k ≤ 12 → minimumGates k ≤ e k

/-- All thirteen cumulative edge counts attain their lower bounds. -/
def Tight (e : Nat → Nat) : Prop :=
  ∀ k, k ≤ 12 → e k = minimumGates k

private theorem firstGates_ge {e : Nat → Nat} (gate : GateBounds e) :
    12405 ≤ firstGates e := by
  have b0 := gate 0 (by decide)
  have b1 := gate 1 (by decide)
  have b2 := gate 2 (by decide)
  have b3 := gate 3 (by decide)
  have b4 := gate 4 (by decide)
  have b5 := gate 5 (by decide)
  have b6 := gate 6 (by decide)
  have b7 := gate 7 (by decide)
  have b8 := gate 8 (by decide)
  have b9 := gate 9 (by decide)
  have b10 := gate 10 (by decide)
  have b11 := gate 11 (by decide)
  have b12 := gate 12 (by decide)
  unfold minimumGates at *
  unfold firstGates
  omega

/-- Section 4's preliminary lower bound follows from the crossing identity,
    the gate lower bounds and the central-gate inequality. -/
theorem preliminary {e : Nat → Nat} {cr h : Nat}
    (identity : cr + 3045 = firstGates e + e 13)
    (partition : e 13 + h = 435)
    (gate : GateBounds e)
    (middle : 2 * h + e 12 ≤ 435) : 9723 ≤ cr := by
  have low := firstGates_ge gate
  have at12 : 291 ≤ e 12 := gate 12 (by decide)
  omega

/-- Section 4 shows that a drawing with at most 9,726 crossings attains
    all thirteen gate lower bounds. -/
theorem tight_of_near_minimum {e : Nat → Nat} {cr h : Nat}
    (identity : cr + 3045 = firstGates e + e 13)
    (partition : e 13 + h = 435)
    (gate : GateBounds e)
    (middle : 2 * h + e 12 ≤ 435)
    (small : cr ≤ 9726) : Tight e := by
  have b0 := gate 0 (by decide)
  have b1 := gate 1 (by decide)
  have b2 := gate 2 (by decide)
  have b3 := gate 3 (by decide)
  have b4 := gate 4 (by decide)
  have b5 := gate 5 (by decide)
  have b6 := gate 6 (by decide)
  have b7 := gate 7 (by decide)
  have b8 := gate 8 (by decide)
  have b9 := gate 9 (by decide)
  have b10 := gate 10 (by decide)
  have b11 := gate 11 (by decide)
  have b12 := gate 12 (by decide)
  unfold firstGates at identity
  unfold Tight
  intro k hk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold minimumGates at * <;> omega

/-- Deduce the crossing lower bound using the tight-case middle-gate bound
    from Section 5 of Cetina et al. -/
theorem exact_lower_bound {e : Nat → Nat} {cr h : Nat}
    (identity : cr + 3045 = firstGates e + e 13)
    (partition : e 13 + h = 435)
    (gate : GateBounds e)
    (middle : 2 * h + e 12 ≤ 435)
    (tightHalving : Tight e → h ≤ 69) : 9726 ≤ cr := by
  by_cases hcr : 9726 ≤ cr
  · exact hcr
  · have small : cr ≤ 9726 := by omega
    have tight := tight_of_near_minimum identity partition gate middle small
    have central := tightHalving tight
    have first := firstGates_ge gate
    omega

#print axioms preliminary
#print axioms tight_of_near_minimum
#print axioms exact_lower_bound

end K30Arithmetic
