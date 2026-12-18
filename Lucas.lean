module

public import Windows

/-! A Lucas certificate checker. The supplied factorization, generator and
residues are all checked inside Lean. -/

@[expose] public section

namespace GoldbachCertificates

def modularPower (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | k+1, e => ((modularPower p a k (e/2))^2 * a^(e%2)) % p

theorem power_cast (p a k e : ℕ) :
    (modularPower p a k e : ZMod p) = (a : ZMod p)^e := by
  induction k generalizing e with
  | zero => rw [modularPower, ZMod.natCast_mod, Nat.cast_pow]
  | succ k ih =>
    rw [modularPower, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih,
      Nat.cast_pow, ← pow_mul, ← pow_add, show e/2*2+e%2=e by omega]

theorem power_ne_one {p a k e : ℕ} (h : modularPower p a k e % p ≠ 1 % p) :
    (a : ZMod p)^e ≠ 1 := by
  intro he
  have hh : (modularPower p a k e : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [power_cast, he, Nat.cast_one]
  exact h ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh)

def FactorChecks (p a : ℕ) : List ℕ → Prop
  | [] => True
  | q :: qs => Nat.Prime q ∧ modularPower p a 32 ((p-1)/q) % p ≠ 1 % p ∧ FactorChecks p a qs

theorem checked_factor {p a q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : FactorChecks p a fs) (hd : q ∣ fs.prod) :
    (a : ZMod p)^((p-1)/q) ≠ 1 := by
  induction fs with
  | nil =>
    rw [List.prod_nil] at hd
    exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons r rs ih =>
    rw [FactorChecks] at hf
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have eq := ((Nat.dvd_prime hf.1).mp h).resolve_left hq.ne_one
      subst r
      exact power_ne_one hf.2.1
    · exact ih hf.2.2 h

theorem check_prime (p a : ℕ) (fs : List ℕ)
    (prod : fs.prod = p-1) (res : modularPower p a 32 (p-1) = 1)
    (checks : FactorChecks p a fs) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← power_cast p a 32, res, Nat.cast_one]
  · intro q hq hd
    exact checked_factor hq fs checks (prod.symm ▸ hd : q ∣ fs.prod)

def PrimeList : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ PrimeList ps

theorem prime_of_mem {p : ℕ} {l : List ℕ} (h : PrimeList l) (hp : p ∈ l) : p.Prime := by
  induction l with
  | nil => simp at hp
  | cons q qs ih =>
    rw [PrimeList] at h
    rcases List.mem_cons.mp hp with he | ht
    · exact he.symm ▸ h.1
    · exact ih h.2 ht

end GoldbachCertificates
