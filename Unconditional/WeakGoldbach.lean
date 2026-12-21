import GoldbachSolution
import MultisetBridge

/-!
The multiset formulation of weak Goldbach from the Prove2Me mission.
The ternary theorem is Elliot Glazer's `PalomarTernaryGoldbach.ternary_goldbach`.
The accompanying build script pins the source revision.
-/

namespace WeakGoldbach

theorem three_primes (n : ℕ) (hodd : Odd n) (hn : 1 < n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n :=
  of_ternary PalomarTernaryGoldbach.ternary_goldbach n hodd hn

end WeakGoldbach
