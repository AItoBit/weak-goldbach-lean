module

public import Mathlib

@[expose] public section

namespace GoldbachCertificates

theorem odd_up_to_10001 (n : ℕ) (hn : 1 < n) (ho : Odd n) (hi : n ≤ 10001) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n := by
  sorry

end GoldbachCertificates
