/-!
In an allowable sequence, the middle two positions hold the same unordered
pair between swaps across their boundary. A half-period ends at the reverse
of its starting permutation. Its first and last blocks therefore hold the
same unordered pair.
-/

namespace MiddleGate

structure Block (α : Type) where
  pair : α
  occupied : Bool

/-- List the pair from each block that contains a swap. -/
def swaps {α : Type} (blocks : List (Block α)) : List α :=
  (blocks.filter Block.occupied).map Block.pair

private theorem swaps_length_le {α : Type} (blocks : List (Block α)) :
    (swaps blocks).length ≤ blocks.length := by
  unfold swaps
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- There are at most as many central swaps as boundary events. The first
    and last blocks share a pair, and that pair can swap in at most one
    of those blocks. -/
theorem cyclic_bound {α : Type} (first last : Block α) (between : List (Block α))
    (closing : first.pair = last.pair)
    (unique : (swaps (first :: between ++ [last])).Nodup) :
    (swaps (first :: between ++ [last])).length ≤ between.length + 1 := by
  have inside := swaps_length_le between
  cases hFirst : first.occupied <;> cases hLast : last.occupied
  · simpa [swaps, hFirst, hLast] using Nat.le_trans inside (Nat.le_succ _)
  · simpa [swaps, hFirst, hLast] using Nat.succ_le_succ inside
  · simpa [swaps, hFirst, hLast] using Nat.succ_le_succ inside
  · simp [swaps, hFirst, hLast, closing] at unique

/-- The middle-block count gives `2h + E≤12 ≤ 435` once the two largest
    edge classes account for all edges outside E≤12 and the blocks account
    for the swaps. -/
theorem inequality_from_blocks {α : Type} (first last : Block α) (between : List (Block α))
    (closing : first.pair = last.pair)
    (unique : (swaps (first :: between ++ [last])).Nodup)
    (e12 h : Nat) (halving : h = (swaps (first :: between ++ [last])).length)
    (partition : e12 + h + (between.length + 1) = 435) :
    2 * h + e12 ≤ 435 := by
  have count := cyclic_bound first last between closing unique
  omega

#print axioms cyclic_bound
#print axioms inequality_from_blocks

end MiddleGate
