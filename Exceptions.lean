module

public import Gaps

/-! A necessary lower bound for the binary exceptional set at any
counterexample to the multiset statement. -/

@[expose] public section

namespace GoldbachCertificates

open scoped Classical

/-- Only binary failures with even argument strictly above the table matter. -/
noncomputable def exceptions (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1002 (n-3)).filter fun m => Even m ∧
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m

theorem bad_count (n : ℕ) (ho : Odd n) (hl : 1 < n) (hf : ¬ Represented n) :
    Nat.primeCounting (n-4) ≤ (exceptions n).card + 1 := by
  let S := (exceptions n).image (fun x => n-x)
  have incl : Nat.primesLE (n-4) ⊆ insert 2 S := by
    intro p hp
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
    by_cases two : p = 2
    · exact Finset.mem_insert.mpr (.inl two)
    have odd := prime.odd_of_ne_two two
    obtain ⟨big, bad⟩ := obstruction n ho hl hf
    obtain ⟨_, even, fail⟩ := bad p prime odd (by omega)
    have far : 1000 < n-p := by
      by_contra! h
      exact hf (extended_window prime odd ho (by omega) (by omega))
    have low := prime.two_le
    have low' : 1002 ≤ n-p := by
      obtain ⟨j, hj⟩ := even
      omega
    apply Finset.mem_insert.mpr
    right
    refine Finset.mem_image.mpr ⟨n-p, ?_, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low', by omega⟩, even, fail⟩
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact (Finset.card_le_card incl).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le 1))

open Real in
theorem bad_count_log (n : ℕ) (ho : Odd n) (hl : 1 < n) (hf : ¬ Represented n) :
    let x : ℝ := ↑(n-4 : ℕ)
    x * log 2 - log (x+1) - 2 * √x * log x ≤
      ((exceptions n).card + 1 : ℝ) * log x := by
  dsimp only
  have large := (obstruction n ho hl hf).1
  have h : (1 : ℝ) ≤ ↑(n-4 : ℕ) := by exact_mod_cast (show 1 ≤ n-4 by omega)
  refine (Chebyshev.theta_ge (n-4)).trans ((Chebyshev.theta_le_pi_mul_log (n-4)).trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bad_count n ho hl hf) (log_nonneg h)

theorem enough_pairs (n : ℕ) (ho : Odd n) (hl : 1 < n)
    (bound : (exceptions n).card + 1 < Nat.primeCounting (n-4)) :
    Represented n := by
  by_contra hf
  exact (not_lt_of_ge (bad_count n ho hl hf)) bound

end GoldbachCertificates
