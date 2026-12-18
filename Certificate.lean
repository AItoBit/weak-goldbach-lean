module

public import Mathlib

@[expose] public section

namespace GoldbachCertificates

/-- Prove2Me definition 66ac4c11-f6e1-4e3a-91b6-4c831dbf2cfb. -/
def survivors (lo hi cutoff : ℕ) : Finset ℕ :=
  let primes := (Finset.Icc 2 cutoff).filter Nat.Prime
  (Finset.Icc (max 2 lo) hi).filter fun q =>
    (primes.filter (fun r => r ∣ q ∧ r ≠ q)).card = 0

theorem survives {q lo hi cutoff : ℕ} (hq : q.Prime) (hl : lo ≤ q) (hu : q ≤ hi) :
    q ∈ survivors lo hi cutoff := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le hq.two_le hl, hu⟩, ?_⟩
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hr', hd, hne⟩ := Finset.mem_filter.mp hr
  have hp := (Finset.mem_filter.mp hr').2
  exact hne ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one)

/-- The integer decoded at position j is the smaller prime used for the
even number at offset 2*j. This predicate needs actual proofs of primality. -/
def ValidBlock (b : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ j < 500000, (w j).Prime ∧ w j ≤ 5569 ∧ (b * 1000000 + 2*j - w j).Prime

/-- Soundness of the witness encoding on the exact s64 interval. -/
theorem s64_of_valid_blocks (cert : ℕ → ℕ → ℕ)
    (valid : ∀ b, 52631500 ≤ b → b < 52632000 → ValidBlock b (cert b))
    (b : ℕ) (hlo : 52631500 ≤ b) (hhi : b < 52632000)
    (n : ℕ) (hn : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) :
    ∃ p ∈ (Finset.Icc 2 5569).filter Nat.Prime,
      ∃ q ∈ survivors (b * 1000000 - 5569)
        (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000, n = p + q := by
  obtain ⟨hb, he⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hb
  obtain ⟨k, hk⟩ := he
  let j := (n - b * 1000000) / 2
  have hj : j < 500000 := by unfold j; omega
  have eq : b * 1000000 + 2*j = n := by unfold j; omega
  obtain ⟨hp, hs, hq⟩ := valid b hlo hhi j hj
  rw [eq] at hq
  refine ⟨cert b j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hs⟩, hp⟩,
    n - cert b j, survives hq (by omega) (by omega), by omega⟩

#print axioms s64_of_valid_blocks
end GoldbachCertificates

