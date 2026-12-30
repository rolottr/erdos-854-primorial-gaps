"""Compare the exhaustive scan with the atlas and verify its witnesses by gcd."""
import math
import sys

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)

# Exact atlas (k = 2..11): (k, M_k, x_k, distinct_gaps, min_missing_even, missing_evens)
ATLAS = (
    (2, 4, 1, 1, 2, (2,)),
    (3, 6, 1, 3, 8, ()),
    (4, 10, 1, 5, 12, ()),
    (5, 14, 113, 7, 16, ()),
    (6, 22, 9439, 10, 20, (20,)),
    (7, 26, 217127, 13, 28, ()),
    (8, 34, 60043, 16, 32, (32,)),
    (9, 40, 20332471, 20, 42, ()),
    (10, 46, 417086647, 23, 48, ()),
    (11, 58, 74959204291, 29, 60, ()),
)


def primorial(k: int) -> int:
    prod = 1
    for i in range(k):
        prod *= PRIMES[i]
    return prod


def verify_internal_gap_witness(k: int, x: int, gap: int) -> None:
    """Verify x and x + gap are consecutive coprimes to P_k in [1, P_k)."""
    pk = primorial(k)
    if gap <= 0 or gap % 2 != 0:
        raise ValueError(f"k={k}: non-positive or odd gap {gap}")
    if not (1 <= x < x + gap < pk):
        raise ValueError(f"k={k}: witness x={x}, x+gap={x+gap} outside [1, {pk})")
    if math.gcd(x, pk) != 1:
        raise ValueError(f"k={k}: left endpoint x={x} not coprime to P_k")
    if math.gcd(x + gap, pk) != 1:
        raise ValueError(f"k={k}: right endpoint x+gap={x+gap} not coprime to P_k")
    for j in range(1, gap):
        if math.gcd(x + j, pk) == 1:
            raise ValueError(f"k={k}: interior coprime at x+{j}={x+j} inside gap {gap}")


def main():
    rows = [list(map(int, row.split())) for row in sys.stdin]
    if len(rows) != len(ATLAS):
        raise ValueError("incomplete scan")
    for row, (k, maximum, x, card, first, missing) in zip(rows, ATLAS):
        expected = set(range(2, maximum + 1, 2)) - set(missing)
        mask = sum(1 << (d // 2) for d in expected)
        if row != [k, maximum, x, mask]:
            raise ValueError(f"atlas mismatch for k={k}: {row}")
        if len(expected) != card or min((*missing, maximum + 2)) != first:
            raise ValueError(f"bad gap statistics for k={k}")
        verify_internal_gap_witness(k, x, maximum)
        print(f"k={k:2}  M={maximum:2}  |D|={card:2}  first missing={first:2}  x={x}")
    maxima = {k: m for k, m, *_ in ATLAS}
    if not maxima[6] > 5 * maxima[2]:
        raise ValueError("lag counterexample failed")


if __name__ == "__main__":
    main()
