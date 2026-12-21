# Weak Goldbach with at most three primes

[WeakGoldbach.lean](WeakGoldbach.lean) states the [mission](https://prove2.me/missions/Weak_Goldbach_Conjecture) verbatim. It covers every odd natural number greater than one. The local argument in [MultisetBridge.lean](MultisetBridge.lean) uses singletons for 3 and 5 and a multiset of three primes for larger inputs. It does not require distinctness, an upper bound or a parity restriction on the primes.

The input for the large case is [Elliot Glazer's Lean proof](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/GoldbachSolution.lean) on Lean 4.36.0, with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. That development supplies the analytic and computational arguments and credits the earlier work in its [README](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/README.md). It is licensed under Apache 2.0. This adapter imports the solution, never the challenge.

From this directory, run `bash check.sh` with Elan, Git and Python 3 installed. The script creates an isolated checkout of the pinned project, compiles the elementary implication, builds the full dependency, then checks the exact target and its transitive axioms. A check of the implication alone does not establish the unconditional result. See the [verification runs](https://github.com/AItoBit/weak-goldbach-lean/actions/workflows/weak-multiset.yml).

This directory is independent of the bounded results in the parent directory. The two projects use different Lean versions. The adapter and verification script were prepared with OpenAI Codex.
