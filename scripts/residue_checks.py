"""Companion checks for the local price note. Python 3.10+, standard library.
These check finite algebra and bounds. They do not compute an unknown spectral functional.
"""
from decimal import Decimal, getcontext
from math import comb, isqrt, log


def entropy(d):
    """Maximal entropy on 0,...,d-1 with mean (d-1)/3, in nats."""
    lo, hi = Decimal(0), Decimal(1)
    for _ in range(215):
        x = (lo + hi) / 2
        if sum((3 * i - d + 1) * x**i for i in range(d)) > 0:
            hi = x
        else:
            lo = x
    return sum(x**i for i in range(d)).ln() - Decimal(d - 1) / 3 * x.ln()


def digit_factorization(p, a):
    d = p**a
    for i in range(d):
        for j in range(d):
            actual = comb(i + j, i) % p if i + j < d else 0
            expected = 1
            for k in range(a):
                x, y = i // p**k % p, j // p**k % p
                expected *= comb(x + y, x) if x + y < p else 0
            assert actual == expected % p
    # In the cyclic algebra, (g-1)^d = 0 since g^d=1.
    coeffs = [0] * d
    for k in range(d + 1):
        coeffs[k % d] += comb(d, k) * (-1)**(d-k)
    assert all(c % p == 0 for c in coeffs)


def determinant(rows):
    """Bareiss elimination with integer pivoting."""
    a = [row[:] for row in rows]
    sign, last = 1, 1
    for i in range(len(a)-1):
        if not a[i][i]:
            j = next(j for j in range(i+1, len(a)) if a[j][i])
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[i][i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                num = pivot*a[j][k] - a[j][i]*a[i][k]
                assert num % last == 0
                a[j][k] = num // last
        last = pivot
    return sign * a[-1][-1]


def blocks(m):
    r = m+1
    a = [[int(i != j) for j in range(r)] for i in range(r)]
    b = [row[:] for row in a]
    b[0][0], b[1][2] = 1, 0
    return a, b


def settings(m):
    r = m+1
    s = 8*(1+isqrt(r-1))
    return r, s, r*s


def support(block, s):
    """Stream nonzero triples. M = [0,d), U = [d,2d), singleton = 2d."""
    r = len(block)
    R = r*s
    d = R*R
    edges = [(b*r+i, b*r+j) for b in range(s)
             for i in range(r) for j in range(r) if block[i][j]]
    for a, b in edges:
        for c, e in edges:
            for f, g in edges:
                yield (a*R+g, c*R+b, f*R+e)
    for i in range(d):
        yield i, d+i, 2*d
        yield 2*d, i, d+i
        yield d+i, 2*d, i


def check_small_tensor():
    m = 2
    r, s, R = settings(m)
    d = R*R
    for block in blocks(m):
        columns = {(d+j, 2*d): j for j in range(d)}
        columns.update({(2*d, j): d+j for j in range(d)})
        columns[(0, d)] = 2*d
        hits = [[0]*(2*d+1) for _ in range(3)]
        seen = set()
        for x, y, z in support(block, s):
            key = (x*(2*d+1) + y)*(2*d+1) + z
            assert key not in seen
            seen.add(key)
            for axis, (i, j, k) in enumerate(((x, y, z), (y, z, x), (z, x, y))):
                col = columns.get((j, k))
                if col is not None:
                    assert col == i
                    hits[axis][i] += 1
        assert all(count == 1 for flag in hits for count in flag)
        assert len(seen) == (R*m)**3 + 3*d
        print(f"m=2, site dimension {2*d+1}, entries equal to one {len(seen)}, all three unit minors OK")
    print("m=2, p=2, lambda=1, lower bound on price difference:",
          1.5*log(R**2 / ((s*(m+0.5))**2 + 3*R**(4/3))))


def main():
    getcontext().prec = 65
    print("p   a   log Q(char 0)   log Q(char p)   difference (nats)")
    for p in (2, 3, 5):
        for a in (2, 3):
            digit_factorization(p, a)
            h, k = entropy(p**a), a*entropy(p)
            assert h > k
            print(f"{p}   {a}   {h:.12f}  {k:.12f}  {h-k:.12f}")
    for m in range(2, 51):
        a, b = blocks(m)
        assert abs(determinant(a)) == m and abs(determinant(b)) == 1
        assert sum(map(sum, a)) == sum(map(sum, b)) == m*(m+1)
    print("Block determinants and counts verified for 2 <= m <= 50.")
    for m in range(2, 10001):
        r, s, R = settings(m)
        # Cube the inequality R^2 - s^2 (m+1/2)^2 > 3 R^(4/3).
        assert (4*R**2 - s**2*(2*m+1)**2)**3 > 12**3*R**4
    print("Exact worst-case separation checked for 2 <= m <= 10000.")
    check_small_tensor()


if __name__ == "__main__":
    main()
