module

public import Mathlib

@[expose] public section

/-!
# Binary Goldbach and the two seed statements

The two searches cover both even residue classes modulo four. Their
conjunction is equivalent to the binary conjecture. This file proves
that reduction and its finite version without assuming either seed.
-/

namespace WeakGoldbach.Seed

def PrimePair (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def StrongGoldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → PrimePair n

/-- The finite search includes n itself so both witnesses fit even
before using positivity of the other prime. -/
def PairTest (n : ℕ) : Prop :=
  (!decide (∃ p : Fin (n + 1), ∃ q : Fin (n + 1),
    Nat.Prime p.val ∧ Nat.Prime q.val ∧ n = p.val + q.val)) = false

theorem pairTest_iff (n : ℕ) : PairTest n ↔ PrimePair n := by
  unfold PairTest
  have test (P : Prop) [Decidable P] : ((!decide P) = false) ↔ P := by
    by_cases h : P <;> simp [h]
  rw [test]
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨p.val, q.val, hp, hq, he⟩
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨⟨p, by omega⟩, ⟨q, by omega⟩, hp, hq, he⟩

/-- The quotient gives the index of the unique block containing n. -/
theorem evenBlock (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    n = 4 * ((n - 4) / 4) + 4 ∨ n = 4 * ((n - 4) / 4) + 6 := by
  obtain ⟨m, hm⟩ := he
  omega

theorem pairOfBlock (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (h₁ : PairTest (4 * ((n - 4) / 4) + 4))
    (h₂ : PairTest (4 * ((n - 4) / 4) + 6)) : PrimePair n := by
  rcases evenBlock n hn he with h | h
  · rw [h]
    exact (pairTest_iff _).mp h₁
  · rw [h]
    exact (pairTest_iff _).mp h₂

/-- Exactly K indices in each search cover all even numbers from 4
through 4K + 2. At K = 0 both sides are empty ranges. -/
theorem finiteSeed_iff (K : ℕ) :
    ((∀ k < K, PairTest (4 * k + 4)) ∧ (∀ k < K, PairTest (4 * k + 6))) ↔
      ∀ n : ℕ, 4 ≤ n → n ≤ 4 * K + 2 → Even n → PrimePair n := by
  constructor
  · rintro ⟨h₁, h₂⟩ n hn hK he
    have hk : (n - 4) / 4 < K := by omega
    exact pairOfBlock n hn he (h₁ _ hk) (h₂ _ hk)
  · intro h
    constructor
    · intro k hk
      exact (pairTest_iff _).mpr (h (4 * k + 4) (by omega) (by omega) ⟨2 * k + 2, by omega⟩)
    · intro k hk
      exact (pairTest_iff _).mpr (h (4 * k + 6) (by omega) (by omega) ⟨2 * k + 3, by omega⟩)

/-- A certificate for blocks indexed by 0 through k, inclusive. -/
theorem finiteSeed_implies (k : ℕ)
    (h₁ : ∀ i ≤ k, (!decide (∃ p : Fin (4 * i + 5), ∃ q : Fin (4 * i + 5),
      Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4 * i + 4 = p.val + q.val)) = false)
    (h₂ : ∀ i ≤ k, (!decide (∃ p : Fin (4 * i + 7), ∃ q : Fin (4 * i + 7),
      Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4 * i + 6 = p.val + q.val)) = false) :
    ∀ n : ℕ, 4 ≤ n → n ≤ 4 * k + 6 → Even n → PrimePair n := by
  intro n hn hK he
  refine (finiteSeed_iff (k + 1)).mp ?_ n hn (by omega) he
  exact ⟨fun i hi => h₁ i (by omega), fun i hi => h₂ i (by omega)⟩

/-- The left side is the conjunction of the original formal statements
seed_goldbach_bb_h1 (f56654bf) and seed_goldbach_bb_h2 (47109d2b). -/
theorem seed_iff_strongGoldbach :
    ((∀ k : Nat, (!decide (∃ p : Fin (4 * k + 5), ∃ q : Fin (4 * k + 5),
       Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4 * k + 4 = p.val + q.val)) = false) ∧
     (∀ k : Nat, (!decide (∃ p : Fin (4 * k + 7), ∃ q : Fin (4 * k + 7),
       Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4 * k + 6 = p.val + q.val)) = false)) ↔
    StrongGoldbach := by
  constructor
  · rintro ⟨h₁, h₂⟩ n hn he
    exact pairOfBlock n hn he (h₁ ((n - 4) / 4)) (h₂ ((n - 4) / 4))
  · intro h
    constructor
    · intro k
      exact (pairTest_iff (4 * k + 4)).mpr
        (h (4 * k + 4) (by omega) ⟨2 * k + 2, by omega⟩)
    · intro k
      exact (pairTest_iff (4 * k + 6)).mpr
        (h (4 * k + 6) (by omega) ⟨2 * k + 3, by omega⟩)

#print axioms seed_iff_strongGoldbach
#print axioms finiteSeed_iff
end WeakGoldbach.Seed


