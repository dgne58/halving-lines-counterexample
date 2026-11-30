/-! Counts for the colored projection orders in Sections 4 and 5 of Cetina et al.
In a 3-decomposable half-period, the three phases change the color order.
Swaps between elements of the same color preserve that order.
-/

namespace BichromaticGates

abbrev Color := Fin 3

/-- In this phase, elements of color x move right past elements of color y.
    The list gives the one-based gate for each adjacent swap. -/
inductive Phase (x y : Color) : List Color → List Nat → List Color → Prop where
  | done (order : List Color) : Phase x y order [] order
  | swap (left right : List Color) {rest : List Nat} {final : List Color} :
      Phase x y (left ++ y :: x :: right) rest final →
      Phase x y (left ++ x :: y :: right) ((left.length + 1) :: rest) final

def countAt (x : Color) (gate : Nat) (order : List Color) : Nat :=
  (order.take gate).count x

private theorem single_swap {x y : Color} (different : y ≠ x) (gate : Nat)
    (left right : List Color) :
    countAt x gate (left ++ x :: y :: right) = countAt x gate (left ++ y :: x :: right) +
      (if gate = left.length + 1 then 1 else 0) := by
  unfold countAt
  by_cases low : gate ≤ left.length
  · have notGate : gate ≠ left.length + 1 := by omega
    simp [List.take_append_of_le_length low, notGate]
  by_cases onGate : gate = left.length + 1
  · rw [List.take_append, List.take_append]
    simp [onGate, different]
  · have high : gate - left.length = (gate - left.length - 2) + 2 := by omega
    rw [List.take_append, List.take_append, high]
    simp [onGate, different]

/-- The number of swaps at a gate equals the drop in the number of
    x-colored elements to its left over the phase. -/
theorem gateConservation {x y : Color} (different : y ≠ x) (gate : Nat) {start final : List Color}
    {gates : List Nat} (phase : Phase x y start gates final) :
    countAt x gate start = countAt x gate final + gates.count gate := by
  induction phase with
  | done order => simp
  | @swap left right rest final _ ih =>
    rw [single_swap different gate left right, ih, List.count_cons]
    by_cases onGate : gate = left.length + 1
    · simp [onGate, Nat.add_assoc]
    · simp [onGate, Ne.symm onGate]

def coloredOrder (a b c : Color) : List Color :=
  List.replicate 10 a ++ List.replicate 10 b ++ List.replicate 10 c

/-- Lemma 12 counts 15 halving swaps across the three bichromatic phases
    of a 30-element decomposable half-period. -/
theorem bichromatic15 {ab ac bc : List Nat}
    (pAB : Phase 0 1 (coloredOrder 0 1 2) ab (coloredOrder 1 0 2))
    (pAC : Phase 0 2 (coloredOrder 1 0 2) ac (coloredOrder 1 2 0))
    (pBC : Phase 1 2 (coloredOrder 1 2 0) bc (coloredOrder 2 1 0)) :
    ab.count 15 + ac.count 15 + bc.count 15 = 15 := by
  have abCount := gateConservation (by decide) 15 pAB
  have acCount := gateConservation (by decide) 15 pAC
  have bcCount := gateConservation (by decide) 15 pBC
  change 10 = 5 + ab.count 15 at abCount
  change 5 = 0 + ac.count 15 at acCount
  change 10 = 5 + bc.count 15 at bcCount
  omega

/-- When one color reaches 19, the geometric cases must cap the others at
    18 and show that at least one of them stays below 18. -/
theorem total_atMost69 (a b c h : Nat) (total : h = 15 + a + b + c)
    (atMostA : a ≤ 19) (atMostB : b ≤ 19) (atMostC : c ≤ 19)
    (caseA : a = 19 → b ≤ 18 ∧ c ≤ 18 ∧ (b ≤ 17 ∨ c ≤ 17))
    (caseB : b = 19 → a ≤ 18 ∧ c ≤ 18 ∧ (a ≤ 17 ∨ c ≤ 17))
    (caseC : c = 19 → a ≤ 18 ∧ b ≤ 18 ∧ (a ≤ 17 ∨ b ≤ 17)) : h ≤ 69 := by
  by_cases ha : a = 19
  · have bound := caseA ha
    omega
  by_cases hb : b = 19
  · have bound := caseB hb
    omega
  by_cases hc : c = 19
  · have bound := caseC hc
    omega
  omega

#print axioms gateConservation
#print axioms bichromatic15
#print axioms total_atMost69

end BichromaticGates
