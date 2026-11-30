/-! Double counting in straight-line drawings with integer orientation tests. -/

namespace CrossingIdentity

private def singles {α : Type} (f : α → Nat) (xs : List α) : Nat := (xs.map f).sum

private def pairs {α : Type} (f : α → α → Nat) : List α → Nat
  | [] => 0
  | a :: rest => singles (f a) rest + pairs f rest

private def triples {α : Type} (f : α → α → α → Nat) : List α → Nat
  | [] => 0
  | a :: rest => pairs (f a) rest + triples f rest

private def quads {α : Type} (f : α → α → α → α → Nat) : List α → Nat
  | [] => 0
  | a :: rest => triples (f a) rest + quads f rest

section Counting
variable {α : Type}

@[simp] private theorem singles_nil (f : α → Nat) : singles f [] = 0 := rfl
@[simp] private theorem singles_cons (f : α → Nat) (a : α) (xs : List α) :
    singles f (a :: xs) = f a + singles f xs := rfl

@[simp] private theorem singles_zero (xs : List α) : singles (fun _ => 0) xs = 0 := by
  induction xs <;> simp [*]

@[simp] private theorem singles_add (f g : α → Nat) (xs : List α) :
    singles (fun a => f a + g a) xs = singles f xs + singles g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [singles_cons, ih]; omega

@[simp] private theorem pairs_add (f g : α → α → Nat) (xs : List α) :
    pairs (fun a b => f a b + g a b) xs = pairs f xs + pairs g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [pairs, singles_add, ih]; omega

@[simp] private theorem triples_add (f g : α → α → α → Nat) (xs : List α) :
    triples (fun a b c => f a b c + g a b c) xs = triples f xs + triples g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [triples, pairs_add, ih]; omega

private theorem quads_add (f g : α → α → α → α → Nat) (xs : List α) :
    quads (fun a b c d => f a b c d + g a b c d) xs = quads f xs + quads g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [quads, triples_add, ih]; omega

private theorem swap_singles (f : α → α → Nat) (xs ys : List α) :
    singles (fun a => singles (f a) ys) xs = singles (fun b => singles (fun a => f a b) xs) ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [singles_cons, singles_add, ih]

private theorem swap_single_pairs (f : α → α → α → Nat) (xs ys : List α) :
    singles (fun a => pairs (f a) ys) xs = pairs (fun b c => singles (fun a => f a b c) xs) ys := by
  induction ys with
  | nil => simp [pairs]
  | cons b ys ih =>
    simp only [pairs, singles_add, ih]
    rw [swap_singles (fun a c => f a b c) xs ys]

private theorem singles_square (f : α → α → Nat) (diagonal : ∀ a, f a a = 0) (xs : List α) :
    singles (fun a => singles (f a) xs) xs = pairs (fun a b => f a b + f b a) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [singles_cons, singles_add, pairs, diagonal, ih]
    omega

/-- A singleton and a disjoint pair form one triple. Each triple gives
    three choices of singleton. -/
private theorem single_and_pair (f : α → α → α → Nat)
    (first : ∀ a c, f a a c = 0) (second : ∀ a b, f a b a = 0) (xs : List α) :
    singles (fun a => pairs (f a) xs) xs =
    triples (fun a b c => f a b c + f b a c + f c a b) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have zero : f a a = fun _ => 0 := funext (first a)
    simp only [singles_cons, pairs, zero, singles_zero, Nat.zero_add, singles_add, triples, pairs_add, ih]
    rw [singles_square (fun b c => f b a c) (fun b => second b a)]
    simp only [pairs_add]
    omega

/-- An unordered quadruple gives six ways to choose two disjoint unordered
    pairs and put them in order. -/
private def sixPairings (f : α → α → α → α → Nat) (a b c d : α) : Nat :=
  f a b c d + f a c b d + f a d b c + f b c a d + f b d a c + f c d a b

private theorem pair_and_pair (f : α → α → α → α → Nat)
    (zero13 : ∀ a b d, f a b a d = 0) (zero14 : ∀ a b c, f a b c a = 0)
    (zero23 : ∀ a b d, f a b b d = 0) (zero24 : ∀ a b c, f a b c b = 0) (xs : List α) :
    pairs (fun a b => pairs (f a b) xs) xs = quads (sixPairings f) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have zero : (fun b => singles (f a b a) xs) = fun _ => 0 := by
      funext b
      rw [show f a b a = fun _ => 0 from funext (zero13 a b)]
      simp
    simp only [pairs, singles_add, pairs_add, zero, singles_zero, Nat.zero_add, ih, quads]
    rw [single_and_pair (fun b c d => f a b c d) (zero23 a) (zero24 a)]
    rw [← swap_single_pairs (fun d b c => f b c a d) xs xs]
    rw [single_and_pair (fun d b c => f b c a d)
      (fun d c => zero14 d c a) (fun d b => zero24 b d a)]
    generalize quads (sixPairings f) xs = tail
    unfold sixPairings
    simp only [triples_add]
    omega

private theorem singles_sublist (f : α → Nat) {xs ys : List α} (h : xs.Sublist ys) :
    singles f xs ≤ singles f ys := by
  induction h with
  | slnil => simp
  | cons a h ih => simp only [singles_cons]; omega
  | cons_cons a h ih => simp only [singles_cons]; omega

private theorem pairs_sublist (f : α → α → Nat) {xs ys : List α} (h : xs.Sublist ys) :
    pairs f xs ≤ pairs f ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih => simp only [pairs]; omega
  | cons_cons a h ih =>
    have hs := singles_sublist (f a) h
    simp only [pairs]; omega

private theorem triples_sublist (f : α → α → α → Nat) {xs ys : List α} (h : xs.Sublist ys) :
    triples f xs ≤ triples f ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih => simp only [triples]; omega
  | cons_cons a h ih =>
    have hs := pairs_sublist (f a) h
    simp only [triples]; omega

private theorem singles_congr (f g : α → Nat) (xs : List α)
    (agree : ∀ a, [a].Sublist xs → f a = g a) : singles f xs = singles g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [singles_cons, agree a ((List.nil_sublist xs).cons_cons a)]
    rw [ih (fun b hb => agree b (hb.cons a))]

private theorem pairs_congr (f g : α → α → Nat) (xs : List α)
    (agree : ∀ a b, [a, b].Sublist xs → f a b = g a b) : pairs f xs = pairs g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [pairs]
    rw [singles_congr (f a) (g a) xs (fun b hb => agree a b (hb.cons_cons a))]
    rw [ih (fun b c h => agree b c (h.cons a))]

private theorem triples_congr (f g : α → α → α → Nat) (xs : List α)
    (agree : ∀ a b c, [a, b, c].Sublist xs → f a b c = g a b c) : triples f xs = triples g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [triples]
    rw [pairs_congr (f a) (g a) xs (fun b c h => agree a b c (h.cons_cons a))]
    rw [ih (fun b c d h => agree b c d (h.cons a))]

private theorem quads_congr (f g : α → α → α → α → Nat) (xs : List α)
    (agree : ∀ a b c d, [a, b, c, d].Sublist xs → f a b c d = g a b c d) :
    quads f xs = quads g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [quads]
    rw [triples_congr (f a) (g a) xs (fun b c d h => agree a b c d (h.cons_cons a))]
    rw [ih (fun b c d e h => agree b c d e (h.cons a))]

private theorem indicator_count (p : α → Bool) (xs : List α) :
    singles (fun a => if p a then 1 else 0) xs = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [singles_cons, List.countP_cons, ih]; omega

private theorem count_or (p q : α → Bool) (disjoint : ∀ a, p a = true → q a = false)
    (xs : List α) : xs.countP (fun a => p a || q a) = xs.countP p + xs.countP q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a with
    | false => simp [List.countP_cons, h, ih]; omega
    | true => simp [h, disjoint a h, ih]; omega

private theorem opposite_pairs (p q : α → Bool) (disjoint : ∀ a, p a = true → q a = false)
    (xs : List α) :
    pairs (fun a b => if (p a && q b) || (q a && p b) then 1 else 0) xs =
      xs.countP p * xs.countP q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [pairs, ih]
    cases hp : p a with
    | false =>
      cases hq : q a with
      | false => simp [hp, hq]
      | true => simp [hp, hq, indicator_count, Nat.mul_add]; omega
    | true => simp [hp, disjoint a hp, indicator_count, Nat.add_mul]; omega

private theorem both_orders_sublist {a b : α} (different : a ≠ b) (xs : List α)
    (ha : a ∈ xs) (hb : b ∈ xs) : [a, b].Sublist xs ∨ [b, a].Sublist xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with atHead | inTail
    · subst x
      have rest : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm different)
      exact Or.inl ((List.singleton_sublist.mpr rest).cons_cons a)
    · rcases List.mem_cons.mp hb with atHead | rest
      · subst x
        exact Or.inr ((List.singleton_sublist.mpr inTail).cons_cons b)
      · exact (ih inTail rest).elim (fun h => Or.inl (h.cons x)) (fun h => Or.inr (h.cons x))

private theorem extend_pair_sublist {a b c : α} (ca : c ≠ a) (cb : c ≠ b)
    (xs : List α) (ab : [a, b].Sublist xs) (hc : c ∈ xs) :
    [a, b, c].Sublist xs ∨ [a, c, b].Sublist xs ∨ [c, a, b].Sublist xs := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    rcases List.sublist_cons_iff.mp ab with abTail | ⟨ys, eq, bys⟩
    · rcases List.mem_cons.mp hc with atHead | inTail
      · subst x
        exact Or.inr (Or.inr (abTail.cons_cons c))
      · rcases ih abTail inTail with h | h | h
        · exact Or.inl (h.cons x)
        · exact Or.inr (Or.inl (h.cons x))
        · exact Or.inr (Or.inr (h.cons x))
    · cases eq
      have hb : b ∈ xs := List.singleton_sublist.mp bys
      have hc : c ∈ xs := (List.mem_cons.mp hc).resolve_left ca
      exact (both_orders_sublist (Ne.symm cb) xs hb hc).elim
        (fun h => Or.inl (h.cons_cons a)) (fun h => Or.inr (Or.inl (h.cons_cons a)))

private theorem singles_mul (m : Nat) (f : α → Nat) (xs : List α) :
    singles (fun a => m * f a) xs = m * singles f xs := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem pairs_mul (m : Nat) (f : α → α → Nat) (xs : List α) :
    pairs (fun a b => m * f a b) xs = m * pairs f xs := by
  induction xs <;> simp [*, pairs, singles_mul, Nat.mul_add]

private theorem singles_const (k : Nat) (xs : List α) :
    singles (fun _ => k) xs = xs.length * k := by
  induction xs <;> simp [*, Nat.add_mul, Nat.add_comm]

private theorem pairs_const (k : Nat) (xs ys : List α) (len : xs.length = ys.length) :
    pairs (fun _ _ => k) xs = pairs (fun _ _ => k) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pairs]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp at len
      simp only [pairs, singles_const, len, ih ys len]

private theorem triples_const (k : Nat) (xs ys : List α) (len : xs.length = ys.length) :
    triples (fun _ _ _ => k) xs = triples (fun _ _ _ => k) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [triples]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp at len
      simp only [triples, pairs_const k xs ys len, ih ys len]

private theorem quads_const (k : Nat) (xs ys : List α) (len : xs.length = ys.length) :
    quads (fun _ _ _ _ => k) xs = quads (fun _ _ _ _ => k) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [quads]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp at len
      simp only [quads, triples_const k xs ys len, ih ys len]

end Counting

abbrev Point := Int × Int

def orient (a b c : Point) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orient_cycle (a b c : Point) : orient b c a = orient a b c := by
  unfold orient
  grind

private theorem orient_swap (a b c : Point) : orient a c b = - orient a b c := by
  unfold orient
  grind

private theorem orient_relation (a b c d : Point) :
    orient a b c - orient a b d + orient a c d - orient b c d = 0 := by
  unfold orient
  grind

private def opposite (x y : Int) : Bool :=
  (decide (x < 0) && decide (0 < y)) || (decide (0 < x) && decide (y < 0))

private def separation (a b c d : Point) : Nat :=
  if opposite (orient a b c) (orient a b d) then 1 else 0

private def crossing (a b c d : Point) : Nat :=
  if opposite (orient a b c) (orient a b d) &&
      opposite (orient c d a) (orient c d b) then 1 else 0

private def crossingContribution (a b c d : Point) : Nat :=
  crossing a b c d + crossing a c b d + crossing a d b c

/-- The number of edge pairs that intersect in their interiors. -/
def crossingCount (points : List Point) : Nat := quads crossingContribution points

/-- Sum the number of separated point pairs over all lines through pairs of points. -/
def separatedCount (points : List Point) : Nat :=
  pairs (fun a b => pairs (separation a b) points) points

/-- Count one for every four-element subsequence, regardless of the point
    coordinates. -/
def quadrupleCount (points : List Point) : Nat := quads (fun _ _ _ _ => 1) points

/-- Count collinear triples for the coordinate certificate's general-position check. -/
def badTriangles (points : List Point) : Nat :=
  triples (fun a b c => if orient a b c = 0 then 1 else 0) points

private theorem contribution_identity (a b c d : Point)
    (hx : orient a b c ≠ 0) (hy : orient a b d ≠ 0)
    (hz : orient a c d ≠ 0) (hw : orient b c d ≠ 0) :
    crossingContribution a b c d + sixPairings separation a b c d = 3 := by
  have r := orient_relation a b c d
  have cy₁ : orient c d a = orient a c d := orient_cycle a c d
  have cy₂ : orient c d b = orient b c d := orient_cycle b c d
  have sw₁ : orient a c b = - orient a b c := orient_swap a b c
  have sw₂ : orient b d c = - orient b c d := orient_swap b c d
  have cy₃ : orient b d a = orient a b d := orient_cycle a b d
  have sw₃ : orient a d b = - orient a b d := orient_swap a b d
  have sw₄ : orient a d c = - orient a c d := orient_swap a c d
  have cy₄ : orient b c a = orient a b c := orient_cycle a b c
  unfold crossingContribution sixPairings crossing separation
  simp only [cy₁, cy₂, sw₁, sw₂, cy₃, sw₃, sw₄, cy₄]
  clear cy₁ cy₂ sw₁ sw₂ cy₃ sw₃ sw₄ cy₄
  generalize orient a b c = x at *
  generalize orient a b d = y at *
  generalize orient a c d = z at *
  generalize orient b c d = w at *
  rcases Int.lt_or_gt_of_ne hx with hx | hx <;>
    rcases Int.lt_or_gt_of_ne hy with hy | hy <;>
    rcases Int.lt_or_gt_of_ne hz with hz | hz <;>
    rcases Int.lt_or_gt_of_ne hw with hw | hw
  all_goals
    first | have nx : ¬ (0 < x) := by omega | have nx : ¬ (x < 0) := by omega
    first | have ny : ¬ (0 < y) := by omega | have ny : ¬ (y < 0) := by omega
    first | have nz : ¬ (0 < z) := by omega | have nz : ¬ (z < 0) := by omega
    first | have nw : ¬ (0 < w) := by omega | have nw : ¬ (w < 0) := by omega
    simp [opposite, Int.neg_pos, hx, hy, hz, hw, nx, ny, nz, nw] <;> omega

private theorem crossing_and_separation_on_sublist (points : List Point)
    (valid : badTriangles points = 0) (a b c d : Point) (h : [a, b, c, d].Sublist points) :
    crossingContribution a b c d + sixPairings separation a b c d = 3 := by
  have small := triples_sublist (fun a b c => if orient a b c = 0 then 1 else 0) h
  unfold badTriangles at valid
  simp [triples, pairs] at small
  apply contribution_identity <;> (intro zero; simp [zero] at small; omega)

/-- Each four-point subset contributes one crossing and two separations,
    or zero crossings and three separations. This gives the crossing identity
    before we group the lines by k. -/
theorem crossing_add_separated (points : List Point) (valid : badTriangles points = 0) :
    crossingCount points + separatedCount points =
    quads (fun _ _ _ _ => 3) points := by
  have pairZero13 (a b d : Point) : separation a b a d = 0 := by
    simp [separation, opposite, orient]
  have pairZero14 (a b c : Point) : separation a b c a = 0 := by
    simp [separation, opposite, orient]
  have pairZero23 (a b d : Point) : separation a b b d = 0 := by
    have z : orient a b b = 0 := by unfold orient; grind
    simp [separation, opposite, z]
  have pairZero24 (a b c : Point) : separation a b c b = 0 := by
    have z : orient a b b = 0 := by unfold orient; grind
    simp [separation, opposite, z]
  unfold crossingCount separatedCount
  rw [pair_and_pair separation pairZero13 pairZero14 pairZero23 pairZero24, ← quads_add]
  exact quads_congr _ _ points (crossing_and_separation_on_sublist points valid)

private def positive (a b c : Point) : Bool := decide (0 < orient a b c)
private def negative (a b c : Point) : Bool := decide (orient a b c < 0)

def leftCount (points : List Point) (a b : Point) : Nat := points.countP (positive a b)
def rightCount (points : List Point) (a b : Point) : Nat := points.countP (negative a b)

private theorem separated_as_products (points : List Point) :
    separatedCount points = pairs (fun a b => leftCount points a b * rightCount points a b) points := by
  unfold separatedCount
  apply pairs_congr
  intro a b _
  have form : separation a b = fun c d =>
      if (positive a b c && negative a b d) || (negative a b c && positive a b d) then 1 else 0 := by
    funext c d
    simp [separation, opposite, positive, negative, Bool.or_comm]
  rw [form]
  apply opposite_pairs
  intro c hc
  simp [positive] at hc
  simp [negative, show ¬ orient a b c < 0 by omega]

private theorem zero_only_endpoints (points : List Point) (valid : badTriangles points = 0)
    {a b c : Point} (ab : [a, b].Sublist points) (hc : c ∈ points) :
    orient a b c = 0 ↔ c = a ∨ c = b := by
  constructor
  · intro zero
    by_cases ca : c = a
    · exact Or.inl ca
    by_cases cb : c = b
    · exact Or.inr cb
    rcases extend_pair_sublist ca cb points ab hc with h | h | h
    · have m := triples_sublist (fun a b c => if orient a b c = 0 then 1 else 0) h
      unfold badTriangles at valid
      simp [triples, pairs, zero, valid] at m
    · have z := orient_swap a b c
      have zo : orient a c b = 0 := by omega
      have m := triples_sublist (fun a b c => if orient a b c = 0 then 1 else 0) h
      unfold badTriangles at valid
      simp [triples, pairs, zo, valid] at m
    · have zo : orient c a b = 0 := (orient_cycle c a b).symm.trans zero
      have m := triples_sublist (fun a b c => if orient a b c = 0 then 1 else 0) h
      unfold badTriangles at valid
      simp [triples, pairs, zo, valid] at m
  · rintro (rfl | rfl) <;> unfold orient <;> grind

private theorem sign_partition (points : List Point) (a b : Point) :
    leftCount points a b + rightCount points a b + points.countP (fun c => decide (orient a b c = 0)) =
      points.length := by
  induction points with
  | nil => rfl
  | cons c points ih =>
    unfold leftCount rightCount at *
    by_cases h : orient a b c = 0
    · simp [positive, negative, h]; omega
    · rcases Int.lt_or_gt_of_ne h with h' | h'
      · have hn : ¬ 0 < orient a b c := by omega
        simp [positive, negative, h, h', hn]; omega
      · have hn : ¬ orient a b c < 0 := by omega
        simp [positive, negative, h, h', hn]; omega

private theorem side_sum (points : List Point) (distinct : points.Nodup)
    (valid : badTriangles points = 0) {a b : Point} (ab : [a, b].Sublist points) :
    leftCount points a b + rightCount points a b + 2 = points.length := by
  have ne : a ≠ b := by simpa using ab.nodup distinct
  have ends : points.countP (fun c => decide (orient a b c = 0)) =
      points.countP (fun c => (c == a) || (c == b)) := by
    apply List.countP_congr
    intro c hc
    simpa using zero_only_endpoints points valid ab hc
  rw [count_or (fun c => c == a) (fun c => c == b)
    (by
      intro c hc
      have he : c = a := by simpa using hc
      simp [he, ne])] at ends
  rw [← List.count_eq_countP, ← List.count_eq_countP,
    distinct.count_of_mem (ab.subset (by simp)), distinct.count_of_mem (ab.subset (by simp))] at ends
  simpa [ends] using sign_partition points a b

/-- Count lines whose smaller open side contains at most k points. -/
def cumulativeEdges (points : List Point) (k : Nat) : Nat :=
  pairs (fun a b => if min (leftCount points a b) (rightCount points a b) ≤ k then 1 else 0) points

/-- Count halving lines with the predicate from the coordinate certificate. -/
def halvingCount (points : List Point) : Nat :=
  pairs (fun a b =>
    let left := leftCount points a b
    let right := rightCount points a b
    if left + right = points.length - 2 ∧ left ≤ right + 1 ∧ right ≤ left + 1
    then 1 else 0) points

/-- For 30 points, E≤13 and the halving count together account for all 435 lines. -/
theorem partition_30 (points : List Point) (len : points.length = 30)
    (distinct : points.Nodup) (valid : badTriangles points = 0) :
    cumulativeEdges points 13 + halvingCount points = 435 := by
  have pairCount : pairs (fun _ _ => 1) points = 435 := by
    rw [pairs_const 1 points (List.replicate 30 (0, 0)) (by simpa using len)]
    decide +kernel
  rw [← pairCount]
  unfold cumulativeEdges halvingCount
  rw [← pairs_add]
  apply pairs_congr
  intro a b ab
  have side := side_sum points distinct valid ab
  rw [len] at side
  simp only [len, show 30 - 2 = 28 by decide]
  generalize leftCount points a b = l at *
  generalize rightCount points a b = r at *
  have total : l + r = 28 := by omega
  by_cases small : min l r ≤ 13
  · have unequal : ¬ (l + r = 28 ∧ l ≤ r + 1 ∧ r ≤ l + 1) := by
      simp only [Nat.min_def] at small
      split at small <;> omega
    simp [small, unequal]
  · have balanced : l + r = 28 ∧ l ≤ r + 1 ∧ r ≤ l + 1 := by
      simp only [Nat.min_def] at small
      split at small <;> omega
    simp [small, balanced]

/-- The weighted sum in the crossing identity for n = 30. The last term
    has coefficient one. -/
def weightedEdges (e : Nat → Nat) : Nat :=
  27 * e 0 + 25 * e 1 + 23 * e 2 + 21 * e 3 + 19 * e 4 + 17 * e 5 +
    15 * e 6 + 13 * e 7 + 11 * e 8 + 9 * e 9 + 7 * e 10 + 5 * e 11 + 3 * e 12 + e 13

private theorem edge_weight_table : ∀ l : Fin 29, l.val * (28 - l.val) +
    weightedEdges (fun k => if min l.val (28 - l.val) ≤ k then 1 else 0) = 196 := by
  decide +kernel

private theorem per_edge_weight (l r : Nat) (sum : l + r = 28) :
    l * r + weightedEdges (fun k => if min l r ≤ k then 1 else 0) = 196 := by
  let v : Fin 29 := ⟨l, by omega⟩
  have t := edge_weight_table v
  change l * (28 - l) + weightedEdges (fun k => if min l (28 - l) ≤ k then 1 else 0) = 196 at t
  rwa [show 28 - l = r by omega] at t

private theorem weight_distributes (points : List Point) :
    weightedEdges (cumulativeEdges points) = pairs (fun a b =>
      weightedEdges (fun k => if min (leftCount points a b) (rightCount points a b) ≤ k then 1 else 0)) points := by
  simp only [weightedEdges, cumulativeEdges, pairs_add, pairs_mul]

/-- Equation (2) of Cetina et al. for 30 integer points in general position.
    The proof uses the four-point identity and counts points on the two sides
    of each line through a pair of points. -/
theorem identity_30 (points : List Point) (len : points.length = 30)
    (distinct : points.Nodup) (valid : badTriangles points = 0) :
    crossingCount points + 3045 = weightedEdges (cumulativeEdges points) := by
  have totals := crossing_add_separated points valid
  have quadCount : quads (fun _ _ _ _ => 3) points = 82215 := by
    rw [quads_const 3 points (List.replicate 30 (0, 0)) (by simpa using len)]
    decide +kernel
  have pairCount : pairs (fun _ _ => 196) points = 85260 := by
    rw [pairs_const 196 points (List.replicate 30 (0, 0)) (by simpa using len)]
    decide +kernel
  have tally : separatedCount points + weightedEdges (cumulativeEdges points) = 85260 := by
    rw [separated_as_products, weight_distributes, ← pairs_add, ← pairCount]
    apply pairs_congr
    intro a b ab
    apply per_edge_weight
    have side := side_sum points distinct valid ab
    omega
  omega

#print axioms crossing_add_separated
#print axioms partition_30
#print axioms identity_30

end CrossingIdentity
