import WeakGoldbach

example (n : ℕ) (hodd : Odd n) (hn : 1 < n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n :=
  WeakGoldbach.three_primes n hodd hn

#check WeakGoldbach.three_primes
#print axioms PalomarTernaryGoldbach.ternary_goldbach
#print axioms WeakGoldbach.three_primes
