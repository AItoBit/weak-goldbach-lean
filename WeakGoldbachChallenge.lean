module

public import Mathlib

/-!
# Weak Goldbach with at most three primes

Every odd natural number greater than one is a sum of at most three primes.
A multiset forgets order and counts repetitions. The prime 2 is allowed.
The cases 3 and 5 can each be represented by a singleton.
-/

public section

namespace WeakGoldbach

/-- The multiset statement of the Prove2Me Weak Goldbach mission. -/
theorem three_primes (n : ℕ) (hodd : Odd n) (hn : 1 < n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n := by
  sorry

end WeakGoldbach
