module

public import Mathlib
import GoldbachSolution

/-!
# The multiset corollary of ternary Goldbach

The input for odd numbers above five is Elliot Glazer's registered
Lean theorem. The elementary conversion is kept separate below.
-/

namespace WeakGoldbach

theorem of_ternary
    (h : ∀ n : ℕ, Odd n → 5 < n →
      ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n)
    (n : ℕ) (hodd : Odd n) (hn : 1 < n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n := by
  by_cases h5 : 5 < n
  · obtain ⟨p, q, r, hp, hq, hr, he⟩ := h n hodd h5
    refine ⟨Multiset.cons p (Multiset.cons q ({r} : Multiset ℕ)), by simp, ?_, ?_⟩
    · intro t ht
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hr
    · simpa [add_assoc] using he
  · obtain ⟨k, hk⟩ := hodd
    have hp : Nat.Prime n := by
      have : n = 3 ∨ n = 5 := by omega
      rcases this with rfl | rfl <;> decide
    exact ⟨{n}, by simp, by simpa using hp, by simp⟩

/-- Every odd natural number greater than one is a sum of at most three primes. -/
public theorem three_primes (n : ℕ) (hodd : Odd n) (hn : 1 < n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n :=
  of_ternary PalomarTernaryGoldbach.ternary_goldbach n hodd hn

end WeakGoldbach
