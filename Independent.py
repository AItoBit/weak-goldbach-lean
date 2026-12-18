"""Independent, standard-library verification of a finite binary Goldbach bound."""
from math import isqrt
from time import perf_counter

LOW, HIGH = 52_631_500_000_000, 52_632_000_000_000
BOUND = 5569
CHUNK = 25_000_000


def odd_primes(limit):
    flags = bytearray([1]) * ((limit + 1) // 2)
    flags[0] = 0
    for d in range(3, isqrt(limit) + 1, 2):
        if flags[d // 2]:
            first = d * d // 2
            flags[first::d] = bytes((len(flags) - first + d - 1) // d)
    return [2 * i + 1 for i, ok in enumerate(flags) if ok]


def segment(a, count, primes, candidates):
    # Entry i represents a - BOUND + 2*i. Even p = 2 cannot work here.
    start = a - BOUND
    size = count + (BOUND - 3) // 2
    flags = bytearray([1]) * size
    for d in primes:
        gap = (-start) % d
        first = (gap + (gap & 1) * d) // 2
        if d * d > start:
            first = (d * d - start) // 2
        if first < size:
            flags[first::d] = bytes((size - first + d - 1) // d)

    # Pack each group of eight odd primality indicators into a byte.
    bits = 0
    for r in range(8):
        bits |= int.from_bytes(flags[r::8], "little") << r
    pending = (1 << count) - 1
    remaining = None
    histogram = {}
    hardest = []
    for p in candidates:
        offset = (BOUND - p) // 2
        if remaining is None:
            hits = pending & (bits >> offset)
            pending ^= hits
            histogram[p] = hits.bit_count()
            if pending.bit_count() < max(2048, count // 1024):
                packed = pending.to_bytes((count + 7) // 8, "little")
                remaining = [8*i + j for i, b in enumerate(packed) if b
                             for j in range(8) if b & (1 << j)]
                if not remaining:
                    hardest = [a + 2 * (hits.bit_length() - 1)]
                    break
        else:
            missing = [i for i in remaining if not flags[i + offset]]
            histogram[p] = len(remaining) - len(missing)
            if not missing:
                hardest = [a + 2*i for i in remaining]
                remaining = []
                break
            remaining = missing
    if remaining is None:
        raise ArithmeticError(f"{pending.bit_count()} unresolved")
    if remaining:
        raise ArithmeticError(f"uncovered even numbers: {[a + 2*i for i in remaining[:10]]}")
    if sum(histogram.values()) != count:
        raise ArithmeticError("coverage accounting error")
    return histogram, hardest


def main():
    t = perf_counter()
    primes = odd_primes(isqrt(HIGH - 1))
    candidates = [p for p in primes if p <= BOUND]
    print(f"{len(primes)} odd sieve primes, {len(candidates)} odd candidates")
    total = {}
    largest = 0
    witnesses = []
    for a in range(LOW, HIGH, 2 * CHUNK):
        count = min(CHUNK, (HIGH - a) // 2)
        hist, cases = segment(a, count, primes, candidates)
        for p, hits in hist.items():
            total[p] = total.get(p, 0) + hits
        last = max(hist)
        if last > largest:
            largest, witnesses = last, []
        if last == largest:
            witnesses.extend(cases)
        print(f"[{a}, {a+2*count}): {count} covered, maximum least p={last}, "
              f"elapsed={perf_counter()-t:.3f}s", flush=True)
    print(f"covered={sum(total.values())}, maximum least p={largest}, "
          f"multiplicity={total[largest]}")
    for n in witnesses:
        print(f"{n} = {largest} + {n-largest}")
    print(f"elapsed={perf_counter()-t:.3f}s")


if __name__ == "__main__":
    main()
