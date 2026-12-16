"""Finite algebra checks for W and two pairs of tensors. Python 3.10+, standard library.
Run with python -I -B w_and_broad_checks.py. This does not simulate a spectral point.
"""
from collections import Counter
from itertools import product
from math import isqrt, log
from fractions import Fraction as F


def verify_overlap(a, b):
    # Left and right sets share sites 0 and 1. Label y is auxiliary.
    left = [0, 1] + list(range(2, a+2))
    right = [0, 1] + list(range(a+2, a+b+2))
    def local(i, l, r):
        x, y, beta = ('x',i), ('y',i), 1-2*i
        if l and r:
            return [((x,y), beta)]
        if l:
            return [((x,), 1), ((y,), 1)]
        if r:
            return [((y,), beta)]
        return [((), 1)]
    got = Counter()
    for i,j in product(left,right):
        extra = tuple(('x',t) for t in (i,j) if t >= 2)
        for (p,v),(q,w) in product(local(0,i==0,j==0),local(1,i==1,j==1)):
            got[tuple(sorted(extra+p+q))] += v*w
    expected = Counter()
    for i in left:
        expected[(('x',i),('y',0))] = 1
        expected[(('x',i),('y',1))] = -1
    for i in right[2:]:
        for j in [0,1]:
            expected[(('x',i),('y',j))] = 1
        for j in left:
            expected[tuple(sorted((('x',i),('x',j))))] = 1
    assert got == expected


def rank_at_least_two(C,N,v,p):
    a,*x = v
    if a == 0:
        return any(y*y % p for y in x)
    diag = [(a+N*y) % p for y in x]
    return (sum(y != 0 for y in diag) >= 2 or
            any((C*a*z-y*y) % p for z,y in zip(diag,x)))


def check_broad():
    count = 0
    for p,d,CN in product((2,3,5),range(3,6),((2,2),(8,1),(3,3),(27,1))):
        for v in product(range(p), repeat=d):
            if any(v):
                assert rank_at_least_two(*CN,v,p)
                count += 1
    for M in range(2,30):
        q = M*M*(M*M+1)
        assert 3*q+(q+1)*M*M == 4*q+M**6
        # Transform by diag(M,1,...,1) on all sites, coefficients (C,U,N).
        assert (M**4, M, M) == tuple(M*t for t in (M**3,1,1))
    print(count, "nonzero residue covectors tested for rank >= 2")
    q = 272
    assert 3*q+273*4**2 == 4*q+4**6 == 5184
    # Exact upper brackets for the three radicals, each width 1/10^12.
    def root_upper(x):
        lo,hi=0,300*10**12
        while hi-lo > 1:
            m=(lo+hi)//2
            if F(m,10**12)**3 < x:
                lo=m
            else:
                hi=m
        return F(hi,10**12)
    bound = root_upper(F(1089,4)**2) + 2*root_upper(q**2) + q*root_upper(F(1,16))
    assert bound < 234
    print("d=273 upper bracket",float(bound),"gap lower bound (nats)",1.5*log(q/float(bound)))


def check_balanced(q,M):
    d=q+2
    z=q+1
    eps=[0]+[(-1)**(i+1) for i in range(1,q+1)]+[0]
    assert sum(eps)==0
    def basis(i):
        return [int(j==i) for j in range(d)]
    # M^2 A as the sum of d signed cubes.
    cubes = []
    for i in range(1,q+1):
        v=basis(0)
        v[i]=M
        cubes.append((eps[i],v))
    cubes.append((1,[x-M*y for x,y in zip(basis(0),eps)]))
    f=basis(0)
    f[z]=-M*M
    cubes.append((-1,f))
    C=[[int(i==j)*eps[i]+eps[i]*eps[j] for j in range(d)] for i in range(d)]
    def term(i,j,k):
        return int(i==0)*(C[j][k]+f[j]*int(k==z))
    D = Counter()
    for sign,v in cubes:
        support=[i for i,t in enumerate(v) if t]
        for i,j,k in product(support, repeat=3):
            D[i,j,k] += sign*v[i]*v[j]*v[k]
    norm2=0
    for i,j,k in product(range(d), repeat=3):
        x=term(i,j,k)+term(j,k,i)+term(k,i,j)
        x+=M*(int(i==j==k)*eps[i]-eps[i]*eps[j]*eps[k])+M**4*int(i==j==k==z)
        assert x*M*M==D[i,j,k]
        if i==z:
            assert x == f[j]*f[k]
        norm2+=x*x
    assert norm2==3*(q*q+q)+3+M*M*(q**3-q)+3*M**4+M**8
    return norm2


def main():
    for a,b in product(range(9),repeat=2):
        verify_overlap(a,b)
    print("81 integer overlap identities passed")
    check_broad()
    for q in (2,4,6,8,26):
        for M in (2,3,5):
            norm2=check_balanced(q,M)
            if (q,M)==(26,2):
                assert norm2==72613==28+269**2+12**2+8**2+4**2
                ub=27+F(27,256)+F(1,2**32)
                assert ub<28
                print("d=28 upper bracket",float(ub),"gap lower bound (nats)",1.5*log(28/float(ub)))
    print("15 balanced tensors checked coefficientwise")


if __name__=="__main__":
    main()
