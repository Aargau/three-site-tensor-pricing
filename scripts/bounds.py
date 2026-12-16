"""Reproduce the price *bounds* and finite tests in the review note.
Python 3.10+, standard library only. No evaluation oracle for P is assumed.
All certified interval endpoints use fractions with outward rounding.
Run python -I -B bounds.py for stdout, with --csv for only the three-prime table.
"""
from fractions import Fraction as F
from math import comb, log, prod
from decimal import Decimal, localcontext
from itertools import product
import sys
W = F(3,2)


def cbrt(x):
    """Enclose a positive real cube root by exact integer comparisons."""
    x = F(x)
    s = 10**16
    lo, hi = 0, s
    while F(hi,s)**3 < x:
        hi *= 2
    while hi-lo>1:
        mid=(lo+hi)//2
        if F(mid,s)**3 < x:
            lo=mid
        else:
            hi=mid
    assert F(lo,s)**3 <= x <= F(hi,s)**3
    return F(lo,s), F(hi,s)


def small_log(x):
    """2 atanh((x-1)/(x+1)) with a geometric tail for 1 <= x <= 2."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    count = 21
    t = 2*sum(z**(2*i+1)/(2*i+1) for i in range(count))
    return t, t+2*z**(2*count+1)/((2*count+1)*(1-z*z))


def ln(x):
    x=F(x)
    assert x>0
    if x<1:
        a,b=ln(1/x)
        return -b,-a
    n=0
    while x>=2:
        x/=2
        n+=1
    a,b=small_log(x)
    c,d=small_log(F(2))
    return a+n*c,b+n*d


def out(x,up=False,digits=6):
    s=10**digits
    k=-((-x*s)//1) if up else (x*s)//1
    return ('-' if k<0 else '')+str(abs(k)//s)+'.'+str(abs(k)%s).zfill(digits)


def bounds(M,p,scale):
    """Unit equilateral triangle. p is a prime and scale is a positive integer."""
    q=M**2*(M**2+1)
    v=0
    m=M
    while m%p==0:
        m//=p
        v+=1
    t0,t1=[scale*v*z for z in ln(p)]
    r0,r1=ln(q)
    b0,b1=ln(q+1)
    h0,h1=W*r0,W*ln(q+2)[1]
    uq=cbrt(q*q)[1]
    a=cbrt(F(1,p**(2*scale*v)))[1]
    pa_l=max(b0,h0-t1)
    pa_u=min(h1,W*ln(3*uq+q*a)[1])
    loss_l,loss_u=max(0,h0-pa_u),h1-pa_l
    gap_l,gap_u=max(-2*t1,h0-pa_u),min(t1,h1-pa_l)
    center_lo,center_hi=min(t0,(W-1)*r0),min(t1,(W-1)*r1)
    assert pa_l<=pa_u and gap_l<=gap_u and loss_l<=loss_u
    assert loss_u<=center_lo+W*ln(4)[0] and loss_l>=center_hi-W*ln(4)[0]
    return [M,q+1,p,scale,out(center_lo),out(center_hi,True),out(pa_l),out(pa_u,True),
            out(loss_l),out(loss_u,True),out(gap_l),out(gap_u,True)]


def edge_example():
    # Three disjoint edge blocks, each 3 x 3 x 1 up to permutation, plus (1,1,1).
    edges = [(0,1),(1,2),(2,0)]
    next_idx = [0]*3
    pts = set()
    for i,j in edges:
        for a,b in product(range(3),repeat=2):
            if a!=b:
                coord=next_idx.copy()
                coord[i]+=a
                coord[j]+=b
                pts.add(tuple(coord))
        for k in range(3):
            next_idx[k]+=3 if k in (i,j) else 1
    pts.add(tuple(next_idx))
    assert len(pts)==19 and next_idx==[7,7,7]
    assert all({x[k] for x in pts}==set(range(8)) for k in range(3))
    # det(J3-I3)=2; a unit rank-2 minor is the leading two by two submatrix.
    b=[[int(i!=j) for j in range(3)] for i in range(3)]
    assert sum(b[0][i]*(b[1][(i+1)%3]*b[2][(i+2)%3]-b[1][(i+2)%3]*b[2][(i+1)%3])
               for i in range(3))==2
    with localcontext() as ctx:
        ctx.prec=65
        w=Decimal('1.5')
        def price(x):
            return w*(1+3*(2+Decimal(2)**(-x))**(1/w)).ln()
        slope=Decimal(2).ln()/(3+Decimal(3)**(-1/w))
        h=Decimal('1e-16')
        diff=(price(0)-price(h))/h
        assert abs(diff-slope)<h
        print('19 ones in 8^3, D=',str(slope)[:21], 'secant=',str(diff)[:21])


def wires():
    def cube(x,y,z):
        return tuple(a*b*c for a,b,c in product(x,y,z))
    for C in range(1,12):
        e,f=(1,0),(0,1)
        parts=[cube(e,(C,1),(1,1)),cube((-C,1),e,f),cube((-1,1),f,e)]
        assert tuple(map(sum,zip(*parts)))==(C,0,0,1,0,1,1,0)
    for q in (4,6,26):
        for M in (2,3,5):
            # basis columns of R, then B^{-1} columns scaled by M^2
            d=q+2
            eps=[0]+[(-1)**(i+1) for i in range(1,q+1)]+[0]
            e=lambda i:[int(j==i) for j in range(d)]
            b=[[x+M*y for x,y in zip(e(0),e(i))] for i in range(1,q+1)]
            b += [[x-M*y for x,y in zip(e(0),eps)], [x-M*M*y for x,y in zip(e(0),e(d-1))]]
            u=eps[1:-1]+[1,0]
            inv=[[M*M*x for x in u]]
            inv+=[[M*(x-y) for x,y in zip(e(i),u)] for i in range(q)]
            inv+=[[x-y for x,y in zip(u,e(d-1))]]
            for i in range(d):
                assert [sum(x*y for x,y in zip(row,inv[i])) for row in zip(*b)]==[M*M*x for x in e(i)]
            assert all(x%M==0 for col in inv[:-1] for x in col)
    print('Three-wire shear and inverse denominator checks passed.')


def main():
    print('M,d,p,lambda,min_lo,min_hi,P_A_lo,P_A_hi,L_A_lo,L_A_hi,gap_lo,gap_hi')
    for p,scale in product((2,3,5),(1,4,12)):
        print(*bounds(30,p,scale),sep=',')
    if '--csv' in sys.argv:
        return
    print('Additional d=273 case:',bounds(4,2,1))
    assert F(bounds(4,2,1)[-2])>F(22646,100000)
    b=27+F(27,256)+F(1,2**32)
    lo,hi=ln(28/b)
    assert W*lo>F(487,10000)
    print('d=28, lambda=12, loss lower bound',out(W*lo),'first-order lower',out(W*lo/12,False,9))
    edge_example()
    wires()
    x=(log(3/(1+1/8+1/8)))
    y=log(3/(2+1/8))+log(3/(2+1/9))
    print('Concentrated vs split:',x,y)
    assert x>y


if __name__=='__main__':
    main()
