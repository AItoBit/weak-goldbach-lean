# Weak Goldbach certificates in Lean 4

The main result is **bounded**. [Solution.lean](Solution.lean) treats every odd natural number from 3 to 10001, inclusive. The [Prove2Me mission](https://prove2.me/missions/Weak_Goldbach_Conjecture) asks for all odd naturals above one.

## Proof

1. Use the singleton multisets for 3 and 5.
2. Decompose each of the 99 even integers from 4 to 200 into two primes. Lean checks the supplied primes with `norm_num`.
3. Cover the odd inputs from 7 to 10001 with the intervals [r + 4, r + 200] for 52 odd primes r. The first prime is 3 and the last is 9871. Each next prime is at most 198 above its predecessor, so consecutive intervals leave no missing odd integer.
4. Subtract the selected prime, apply the even table and form a multiset. The argument allows repetitions.

The [separate Palomar snapshot](https://github.com/AItoBit/weak-goldbach-lean/tree/palomar-10001) contains the statement template and comparison configuration. Solution imports Mathlib directly. Run `lake exe cache get`, `lake build` and `lake env lean Audit.lean`. The axiom report should contain only standard Lean axioms.

## Unbounded statements

[Windows.lean](Windows.lean) checks three results about the limits of prime translation.

- Above every threshold there is a window of 99 consecutive odd inputs represented by at most three primes.
- A counterexample above one would exceed 10001. Subtracting any odd prime at most n − 4 would produce an even number above 200 without a binary representation. Different subtracted primes give different remainders.
- For any fixed cutoff B there are arbitrarily large odd inputs 3p with p prime such that none of 3p − d for 0 ≤ d ≤ B is prime. Choose p larger than B + 3 in the residue class −1 modulo (B+3)! by Dirichlet's theorem. Then d+3 is a proper divisor of 3p − d. These inputs already have the representation p+p+p. This rules out covering the entire tail by translating a single fixed finite table of binary representations by primes.

These results do not prove the universal multiset statement. The Palomar comparison at commit dfb6c8e94a7aa112dc33ffbc03dece956b3da830 concerns the bounded result only.

## Inside the gaps

[Gaps.lean](Gaps.lean) and [Table.lean](Table.lean) extend the binary table to 1000. The universal claim reduces to odd n above 10001 with no prime in [n−1000, n−4]. The theorem `blocks_in_gaps` constructs arbitrarily high blocks of 400 consecutive odd integers that all satisfy the original gap condition [n−200, n−4] and are all representable. Choose a large prime p congruent to 1 modulo 1000! and take n = p + 202 + 2j for 0 ≤ j < 400. Each candidate r in the old window has the proper divisor r−p+1. The table covers n−p.

[Exceptions.lean](Exceptions.lean) counts the even numbers between 1002 and n−3 with no binary representation. Any counterexample would require at least π(n−4)−1 such numbers, since subtracting distinct eligible odd primes gives distinct failures. The file also gives a numerical lower bound using Mathlib's Chebyshev inequalities. A matching strict upper bound for every remaining n is not established.

### Certificates for the scan

Run `node scan.mjs` and `python3 generate.py` from the repository root. The numerical scan identifies 2572 odd inputs in 308 intervals below one billion. Its [CSV](gaps.csv) has one row for each pair p,q of consecutive primes with gap greater than 198. The affected odd inputs run from p+202 through q+2. The largest observed gap is 282.

[Lucas.lean](Lucas.lean) implements a Lucas primality checker. [Anchors.lean](Anchors.lean) certifies all 308 left endpoints and the factors needed for their certificates. The theorem `listed_windows` covers every odd n above 10001 from p+202 to p+1000 for each listed p. The generation scripts are outside the trust boundary. Lean does not prove that the scan found every gap or that the right endpoints are consecutive primes. No proof of the entire range through one billion is claimed.

## Other results

- [Seed.lean](Seed.lean) proves that the two unbounded binary residue-class tests together are equivalent to strong Goldbach. It includes a bounded equivalence.
- [Certificate.lean](Certificate.lean) proves the implication from valid prime witness tables to the sieve claim for [s64](https://prove2.me/theorems/f23cdcc0-b714-5f6c-a778-21d254525408). The validity hypothesis remains to be proved in Lean. Neither auxiliary file is used by the bounded theorem.

## Separate computation

Run `node Sieve.mjs` to recreate the compressed witness tables and [per-block checksums](blocks.csv), then `node Sieve.mjs --verify` to read them back. Each block contains 500000 little-endian unsigned 16-bit integers. Entry j is p for the even integer n = 1000000 b + 2 j. The other prime is n − p. SHA-256 covers the uncompressed bytes. Run `python3 Independent.py` for a separate bitset calculation.

Both programs cover 250000000 even integers in [52631500000000, 52632000000000). They find a maximum least prime of 2659. These computations are outside Lean. They do not prove the unbounded conjecture or supply the entire binary input to [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach/tree/393d56d4bc4502a2e613e06cf8e13cc28d2a819c).

AI-assisted development with ChatGPT. The project is maintained by AItoBit.
