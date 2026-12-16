"""Finite checks for the divided-power contraction note. Standard Python 3.10+."""
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod, gcd


def matrix(n, a):
    """Output rows k, input columns i, and a functional on the j input."""
    d = len(a)
    return [[a[k-i] * comb(n+k, k-i) if i <= k else 0
             for i in range(d)] for k in range(d)]


def rank_mod(M, p):
    rows = [[x % p for x in row] for row in M]
    d = len(rows)
    rank = 0
    for j in range(d):
        pivot = next((k for k in range(rank, d) if rows[k][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][j], -1, p)
        for k in range(rank+1, d):
            q = rows[k][j] * inverse % p
            if q:
                rows[k] = [(x-q*y) % p for x, y in zip(rows[k], rows[rank])]
        rank += 1
    return rank


def check_singular(n, d, p):
    top = 0
    total = 0
    for entries in product(range(p), repeat=d-1):
        a = (0,) + entries
        M = matrix(n, a)
        rank = rank_mod(M, p)
        assert rank < d
        predicted = d-1 - ((n+d-1)//p - n//p)
        assert rank <= predicted
        if a[1]:
            assert rank == predicted
        assert (rank == d-1) == (prod(a[1]*(n+i) for i in range(1, d)) % p != 0)
        top = max(top, rank)
        total += 1
    assert top == d-1 - ((n+d-1)//p - n//p)
    if n == 0:
        assert top == (d-1) - (d-1)//p
    if d == n+1 and n < p <= 2*n:
        assert top == d-2
    return total, top


def divisors(M):
    """Gcd of all minors at each order 1,...,d-1."""
    @lru_cache(None)
    def det(rows, cols):
        if not rows:
            return 1
        return sum((-1)**j * M[rows[0]][k] * det(rows[1:], cols[:j]+cols[j+1:])
                   for j, k in enumerate(cols) if M[rows[0]][k])

    out = []
    for size in range(1, len(M)):
        choices = list(combinations(range(len(M)), size))
        out.append(gcd(*(det(r,c) for r in choices for c in choices)))
    det.cache_clear()
    return out


def check_minors():
    count = 0
    for d in range(2, 7):
        for n in (0, 1, d-1, 7, 20):
            shift = divisors(matrix(n, [0,1]+[0]*(d-2)))
            for c, b in product((-3,-1,0,1,2,6), (1,2,-3)):
                a = [0,c]+[b*(-1)**j for j in range(2,d)]
                trial = divisors(matrix(n, a))
                for x,y in zip(shift, trial):
                    assert y % x == 0
                    for p in (2,3,5,7):
                        if c % p:
                            assert (y//x) % p != 0
                count += 1
    print(f"All minor gcds checked in {count} integral examples.")


def main():
    tests = [(n, d, p) for d in range(2, 10) for n in sorted({0, 1, d-1, d+2})
             for p in (2, 3, 5, 7, 11, 13) if p**(d-1) <= 25_000]
    count = 0
    for n, d, p in tests:
        t, top = check_singular(n, d, p)
        count += t
        if (n, d, p) in {(0, 4, 2), (0, 9, 3), (5, 6, 7)}:
            print(f"n={n}, d={d}, p={p}, max singular rank {top}, rational {d-1}")
    print(f"Exhaustive checks passed for {count:,} singular contractions over {len(tests)} (n,d,p) cases.")
    for n in range(1, 101):
        d = n+1
        a = [0, 1] + [0]*(d-2)
        M = matrix(n, a)
        assert all(M[k][i] == ((n+i+1) if k == i+1 else 0)
                   for i in range(d) for k in range(d))
    print("Interval slices checked for n=1,...,100.")
    check_minors()


if __name__ == "__main__":
    main()
