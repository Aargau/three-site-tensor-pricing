"""Exact finite checks for the review addendum. Standard library only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
import json

if not __debug__:
    raise RuntimeError("Run without -O. Checks require assertions.")


def det(rows):
    """Fraction-free elimination over Z."""
    a = [list(row) for row in rows]
    n = len(a)
    sign = prev = 1
    for k in range(n - 1):
        i = next((i for i in range(k, n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * a[i][j] - a[i][k] * a[k][j]
                assert num % prev == 0
                a[i][j] = num // prev
        prev = pivot
    return sign * a[-1][-1]


def tensor(q, m):
    """Build R_m independently from the d-term rational decomposition."""
    d = q + 2
    eps = [(-1)**j for j in range(q)]
    assert sum(eps) == 0
    vs = [{0: 1, i: m} for i in range(1, q+1)]
    vs += [{0: 1, **{i+1: -m*x for i, x in enumerate(eps)}}, {0: 1, d-1: -m*m}]
    assert abs(det([[v.get(i, 0) for v in vs] for i in range(d)])) == m**d
    num = defaultdict(int)
    for v, sign in zip(vs, eps + [1, -1], strict=True):
        for key in product(v, repeat=3):
            num[key] += sign * prod(v[i] for i in key)
    assert all(x % (m*m) == 0 for x in num.values())
    arr = {k: x//(m*m) for k, x in num.items() if x}
    assert abs(det([[arr.get((0,i,j), 0) for j in range(d)] for i in range(d)])) == 1
    assert norm2(arr) == 3*q*(q+1) + 3 + 3*m**4 + (q**3-q)*m*m + m**8
    return arr


def norm2(arr):
    return sum(x*x for x in arr.values())


def four_squares(n):
    """Greedy finite search, complete by Lagrange's theorem."""
    for a in range(isqrt(n), -1, -1):
        na = n - a*a
        for b in range(isqrt(na), -1, -1):
            nb = na - b*b
            for c in range(isqrt(nb), -1, -1):
                rem = nb - c*c
                d = isqrt(rem)
                if d*d == rem:
                    return [a,b,c,d]
    raise ArithmeticError(n)


def rank_counts(q, m, p):
    d = q+2
    assert m % p == 0
    arr = tensor(q, m)
    good = diag = 0
    for x in product(range(p), repeat=d):
        if not any(x):
            continue
        mat = [[0]*d for _ in x]
        for (i,j,k), c in arr.items():
            mat[j][k] += x[i]*c
        full = det(mat) % p != 0
        assert full == bool(x[0])
        good += full
        diag += all(x)
    assert good == (p-1)*p**(d-1) and diag == (p-1)**d
    print(f"Exhaustive d={d} m={m} p={p} full R={good} diagonal={diag} of {p**d-1}")


def family():
    primes = (2,3,5)
    M = prod(primes)
    q, d = 26, 28
    ref = tensor(q, M)
    target = 1 + norm2(ref)
    assert target == 656118227110
    assert norm2(tensor(q,2)) == 72613
    print("Analytic d=28 p=2 full R=134217728 diagonal=1 of 268435455")
    print(f"Common squared Frobenius norm of the padded tensors = {target}")
    for m in range(1, M+1):
        if M % m:
            continue
        arr = tensor(q, m)
        # Verify the change of basis to R_M on every coordinate, including zeros.
        u = M//m
        w = [1] + [u]*q + [u*u]
        for i,j,k in product(range(d), repeat=3):
            assert arr.get((i,j,k),0)*w[i]*w[j]*w[k] == u*u*ref.get((i,j,k),0)
        shear = four_squares(target - 1 - norm2(arr))
        padded = arr.copy()
        padded[d,d,d] = 1
        for i, x in enumerate(shear):
            padded[i,d,d] = x
        assert norm2(padded) == target
        kept = []
        for p in primes:
            if m % p == 0:
                # All three leg maps are units here, also after division by u^2.
                assert u % p and prod(w) % p
                kept.append(p)
            else:
                # The basis determinant m^d and all diagonal weights are p-units.
                assert pow(m,d,p) and (m*m) % p
        assert prod(kept) == m
        print(json.dumps(dict(m=m, kept=kept, shear=shear)))
    # Fold bound for the padded equilateral tensor. For x >= 1, log x >= 1 - 1/x.
    bound = F(3,2) * (1 - (28 + F(27,256) + F(1,2**32))/29)
    assert bound > F(4626,100000)
    print(f"Exact lower bound at every retained prime, lambda=12: {bound} > 0.04626")
    print("All eight exact coordinate checks passed. Prices use the stated axioms.")


if __name__ == "__main__":
    for args in [(4,2,2), (4,3,3), (6,2,2)]:
        rank_counts(*args)
    family()
