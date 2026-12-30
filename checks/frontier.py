"""Verify the finite even-gap certificate by residue covers and integer bitsets."""
import json
from math import gcd, isqrt, prod
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sieve_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes(len(sieve[p * p :: p]))
    return [i for i in range(2, limit + 1) if sieve[i]]


def template(primes, base, span):
    """Charge each site to its first covering prime. See README for the repair proof."""
    check(0 < span < 1000**2, "span too long for the divisor bound")
    taken = bytearray(span + 1)
    reserve = 0
    for p, r in zip(primes, base):
        if r == -1:
            check(p > 1000, "small prime reserved")
            reserve += 1
        else:
            check(0 <= r < p, "invalid base residue")
            if p <= 1000:
                taken[r::p] = b"\x01" * len(taken[r::p])
    small = taken.copy()
    cost = [0] * (span + 1)
    for p, r in zip(primes, base):
        if r == -1 or p <= 1000:
            continue
        load = taken[r::p].count(0)
        taken[r::p] = b"\x01" * len(taken[r::p])
        for x in range(r, span + 1, p):
            cost[x] += max(0, load - 1)
    holes = taken.count(0)
    cheap = [x for x, c in enumerate(cost) if not small[x] and holes + 2*c <= reserve]
    bits = bytearray(span // 16 + 1)
    for x in cheap:
        check(x % 2 == 0, "odd endpoint")
        bits[x // 16] |= 1 << ((x // 2) % 8)
    endpoints = int.from_bytes(bits, "little")
    diffs = 0
    for x in cheap[:1500]:
        diffs |= endpoints >> (x // 2)
    print(f"Template: {len(cheap)} endpoints, {holes} holes, {reserve} spare primes")
    return diffs & ~3  # Ignore zero and handle gap two separately.


def verify_patch(primes, high, length, start, edits):
    """Check all sites directly in the shifted cover, including both endpoints."""
    residues = high.copy()
    check(len(dict(edits)) == len(edits), "duplicate edit")
    for i, r in edits:
        check(0 <= i < len(primes), "bad prime index")
        residues[i] = r
    covered = bytearray(length + 1)
    for p, r in zip(primes, residues):
        check(0 <= r < p, "invalid residue")
        first = (r - start) % p
        covered[first::p] = b"\x01" * len(covered[first::p])
    check(not covered[0] and not covered[-1], f"endpoint blocked for {length}")
    check(covered.find(0, 1, length) == -1, f"interior hole for {length}")


def verify(data):
    primes = sieve_primes(105533)
    limit = data["limit"]
    check(limit == 762996, "unexpected cutoff")
    check(len(primes) == data["k"] == 10070 == len(data["base"]) == len(data["high"]),
          "prime vector length mismatch")
    period = prod(primes)
    x = period // 2 - 4
    check(1 <= x < x + 2 < period and gcd(period, x) == gcd(period, x + 2) == 1
          and gcd(period, x + 1) > 1, "bad internal gap of length two")
    diffs = template(primes, data["base"], data["span"]) | (1 << 1)
    for length, start, edits in data["patches"]:
        check(4 <= length <= limit and length % 2 == 0, "invalid length")
        bit = 1 << (length // 2)
        check(not diffs & bit, f"duplicate length {length}")
        verify_patch(primes, data["high"], length, start, edits)
        diffs |= bit
    check(diffs == (1 << (limit // 2 + 1)) - 2, "incomplete even-gap certificate")
    print(f"k={len(primes)}: all {diffs.bit_count()} even lengths through {limit} "
          f"verified with {len(data['patches'])} direct patches")


if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("frontier.json").read_bytes()))
