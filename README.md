# Weak Goldbach with at most three primes

[Prove2Me mission](https://prove2.me/missions/Weak_Goldbach_Conjecture) · [Statement](WeakGoldbachChallenge.lean) · [Proof](WeakGoldbachSolution.lean) · [Comparator](comparator.json)

For every odd natural number greater than one, there is a multiset of at most three primes whose sum equals that number. The statement allows repetitions, ignores order and permits the prime two. The bound counts summands with their multiplicities.

## Proof and scope

[Harald Helfgott](https://arxiv.org/abs/1312.7748v2) proved the ternary Goldbach theorem. We use [Elliot Glazer's registered Lean proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000074&version=1), which takes a different analytic route. This branch is a thin wrapper for a corollary. All analytic and computational work comes from the [pinned upstream project](https://github.com/elliotglazer/ternary-goldbach/tree/bfc85f92f9b4bb369dd488316342444b3da4a666), including its proofs of the inputs needed for the large and finite ranges. See its [credits and sources](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/README.md).

For odd $n>5$, the imported theorem supplies primes $p,q,r$ with $p+q+r=n$. Consing $p$ and $q$ onto the singleton containing $r$ gives a multiset of cardinality three even when entries coincide. Its sum is $p+(q+r)$, equal to $n$ by associativity. For odd $1<n\le 5$, the only possibilities are $3$ and $5$, each prime, so the singleton works. Exactly three primes would sum to at least six. For example, $7=2+2+3$ and $9=3+3+3$ both use repeated summands.

The public theorem has no extra premise, bound or distinctness condition. The formalization does not assert binary Goldbach or a converse to the reduction.

## Reproduction

Use Lean 4.36.0 and the dependency revisions in the manifest. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build WeakGoldbachSolution
printf '%s\n' 'import WeakGoldbachSolution' '#check WeakGoldbach.three_primes' '#print axioms WeakGoldbach.three_primes' | lake env lean --stdin
lake build WeakGoldbachChallenge
```

The Challenge contains a deliberate statement placeholder for Comparator. The Solution imports only Mathlib and GoldbachSolution. It never imports either challenge. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Earlier CI](https://github.com/AItoBit/weak-goldbach-lean/actions/runs/50710747984/job/156480427208) checked the [original multiset adapter](https://github.com/AItoBit/weak-goldbach-lean/tree/4a6927991f9ac95db15ba415322ab4ec8bcd0be8/Unconditional). The Palomar workflow checks this separate packaging on its own commit. A preflight is distinct from registration.

AItoBit maintains this adapter. OpenAI Codex prepared the Lean conversion and packaging. See [formalization.yaml](formalization.yaml) for attribution and scope. This branch is licensed under Apache 2.0.
