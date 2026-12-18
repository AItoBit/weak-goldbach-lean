module

public import Solution

/-!
# Translating a finite binary table by odd primes

There are arbitrarily high windows where the table suffices. For every fixed
cutoff there are also arbitrarily high, explicitly representable odd inputs
where *no* prime translate of that table can certify the representation.
-/

@[expose] public section

namespace GoldbachCertificates

def Represented (n : ℕ) : Prop :=
  ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n

theorem of_three {p q r n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : p + q + r = n) : Represented n := by
  refine ⟨Multiset.cons p (Multiset.cons q ({r} : Multiset ℕ)), by simp, ?_, ?_⟩
  · intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  · simpa [add_assoc] using hs

theorem prime_window {r n : ℕ} (hr : r.Prime) (ho : Odd r) (hn : Odd n)
    (hl : r + 4 ≤ n) (hu : n ≤ r + 200) : Represented n := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := ho
  have he : Even (n - r) := ⟨i-j, by omega⟩
  obtain ⟨p, q, hp, hq, heq⟩ := binary200 (n-r) he (by omega) (by omega)
  exact of_three hp hq hr (by omega)

theorem arbitrarily_high_windows (N : ℕ) :
    ∃ a > N, Odd a ∧ ∀ j : ℕ, j < 99 → Represented (a + 2*j) := by
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (N + 3)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := ho
  refine ⟨p+4, by omega, ⟨k+2, by omega⟩, ?_⟩
  intro j hj
  exact prime_window hp ⟨k, hk⟩ ⟨k+2+j, by omega⟩ (by omega) (by omega)

/-- A failure would force distinct binary failures for every eligible odd prime. -/
theorem obstruction (n : ℕ) (hn : Odd n) (h1 : 1 < n) (h : ¬ Represented n) :
    10001 < n ∧
    ∀ r : ℕ, r.Prime → Odd r → r + 4 ≤ n →
      200 < n-r ∧ Even (n-r) ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n-r := by
  constructor
  · by_contra! hsmall
    exact h (odd_up_to_10001 n h1 hn hsmall)
  · intro r hr ho hl
    have hu : ¬ n ≤ r + 200 := fun hu => h (prime_window hr ho hn hl hu)
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := ho
    refine ⟨by omega, ⟨i-j, by omega⟩, ?_⟩
    rintro ⟨p, q, hp, hq, he⟩
    exact h (of_three hp hq hr (by omega))

/-- Dirichlet gives p = -1 modulo (B+3)!. For every d ≤ B,
d+3 divides 3(p+1) and hence 3p-d, where it is a proper divisor. -/
theorem no_fixed_table (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < 3*p ∧ Odd (3*p) ∧ Represented (3*p) ∧
      ∀ d : ℕ, d ≤ B → ¬ (3*p-d).Prime := by
  let M := Nat.factorial (B+3)
  letI : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have unit : IsUnit (-1 : ZMod M) := isUnit_one.neg
  obtain ⟨p, hbig, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit (N+B+3)
  have hm : M ∣ p+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hmod, neg_add_cancel]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨p, hp, by omega, ⟨3*k+1, by omega⟩, of_three hp hp hp (by omega), ?_⟩
  intro d hd hprime
  have hdiv : d+3 ∣ M := Nat.dvd_factorial (by omega) (by omega)
  have hmul : d+3 ∣ 3*(p+1) := dvd_mul_of_dvd_right (hdiv.trans hm) 3
  have hsub : d+3 ∣ 3*p-d := by
    rw [show 3*p-d = 3*(p+1)-(d+3) by omega]
    exact Nat.dvd_sub hmul (dvd_refl _)
  rcases (Nat.dvd_prime hprime).mp hsub with he | he <;> omega

/-- The remaining universal goal is equivalent to its restriction to the
odd inputs with no prime in the preceding binary window. -/
theorem gap_reduction :
    (∀ n : ℕ, Odd n → 1 < n → Represented n) ↔
    (∀ n : ℕ, Odd n → 10001 < n →
      (∀ r : ℕ, n-200 ≤ r → r ≤ n-4 → ¬ r.Prime) → Represented n) := by
  constructor
  · intro h n hn hl _
    exact h n hn (by omega)
  · intro gaps n hn h1
    by_contra fail
    obtain ⟨hl, bad⟩ := obstruction n hn h1 fail
    apply fail
    apply gaps n hn hl
    intro r hr hr' hp
    have ho := hp.odd_of_ne_two (by omega)
    have h := (bad r hp ho (by omega)).1
    omega

end GoldbachCertificates
