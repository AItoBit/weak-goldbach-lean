module

public import Table
public import Anchors

@[expose] public section

namespace GoldbachCertificates

theorem extended_window {p n : ℕ} (hp : p.Prime) (ho : Odd p) (hn : Odd n)
    (hl : p + 4 ≤ n) (hu : n ≤ p + 1000) : Represented n := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := ho
  have he : Even (n-p) := ⟨i-j, by omega⟩
  obtain ⟨a, b, ha, hb, hab⟩ := binary1000 (n-p) he (by omega) (by omega)
  exact of_three ha hb hp (by omega)

/-- Every odd input in a listed window is covered, independently of
whether the numerical search has found all such windows. -/
theorem listed_windows {p n : ℕ} (g : List ℕ) (hg : g ∈ anchors) (hp : p ∈ g)
    (hn : Odd n) (hl : p + 202 ≤ n) (hu : n ≤ p + 1000) (large : 10001 < n) :
    Represented n := by
  have h := anchor_prime g hg hp
  exact extended_window h (h.odd_of_ne_two (by omega)) hn (by omega) hu

/-- All 400 inputs have a prime-free interval from n-200 to n-4.
A single more distant prime works for the entire block. -/
private theorem blocks_aux (N M : ℕ) (hM : M ≠ 0)
    (divides : ∀ d : ℕ, 1 ≤ d → d ≤ 1000 → d ∣ M) :
    ∃ a > N, Odd a ∧ ∀ j : ℕ, j < 400 →
      Represented (a+2*j) ∧
      ∀ r : ℕ, a+2*j-200 ≤ r → r ≤ a+2*j-4 → ¬ r.Prime := by
  letI : NeZero M := ⟨hM⟩
  have unit : IsUnit (1 : ZMod M) := isUnit_one
  obtain ⟨p, hbig, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit (N+1001)
  have hm : M ∣ p-1 := by
    have e : (p : ZMod M) = ((1 : ℕ) : ZMod M) := by simpa using hmod
    have h : p ≡ 1 [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp h.symm
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := ho
  refine ⟨p+202, by omega, ⟨k+101, by omega⟩, ?_⟩
  intro j hj
  refine ⟨extended_window hp ⟨k, hk⟩ ⟨k+101+j, by omega⟩ (by omega) (by omega), ?_⟩
  intro r hr hr' hprime
  let d := r-p+1
  have hd : d ∣ M := divides d (by unfold d; omega) (by unfold d; omega)
  have hdr : d ∣ r := by
    have e : p-1+d = r := by unfold d; omega
    have hs := dvd_add (hd.trans hm) (dvd_refl d)
    rw [e] at hs
    exact hs
  rcases (Nat.dvd_prime hprime).mp hdr with e | e <;> unfold d at e <;> omega

theorem blocks_in_gaps (N : ℕ) :
    ∃ a > N, Odd a ∧ ∀ j : ℕ, j < 400 →
      Represented (a+2*j) ∧
      ∀ r : ℕ, a+2*j-200 ≤ r → r ≤ a+2*j-4 → ¬ r.Prime := by
  exact blocks_aux N (Nat.factorial 1000) (Nat.factorial_pos _).ne'
    (fun d hd hu => Nat.dvd_factorial hd hu)

theorem remaining_iff :
    (∀ n : ℕ, Odd n → 1 < n → Represented n) ↔
    (∀ n : ℕ, Odd n → 10001 < n →
      (∀ r : ℕ, n-1000 ≤ r → r ≤ n-4 → ¬ r.Prime) → Represented n) := by
  constructor
  · intro h n hn hl _
    exact h n hn (by omega)
  · intro gaps n hn h1
    by_cases small : n ≤ 10001
    · exact odd_up_to_10001 n h1 hn small
    by_contra fail
    apply fail
    apply gaps n hn (by omega)
    intro r hr hr' hp
    exact fail (extended_window hp (hp.odd_of_ne_two (by omega)) hn (by omega) (by omega))

end GoldbachCertificates
