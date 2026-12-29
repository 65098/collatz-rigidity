"""Exact arithmetic for short moving-frame columns and integer lift of the odd-edge identity."""
from fractions import Fraction as Q
from collections import Counter
from math import comb

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def run(x,t):
    b=0
    for i in range(t):
        b+=x%2
        x=step(x)
    return x,b

def columns():
    samples=0
    for r in range(1,8):
        c=Counter()
        for v in range(4**r):
            z,b=run(v,2*r)
            c[b]+=1
            for y in (1,13,23,81):
                assert run(4**r*y+v,2*r)==(3**b*y+z,b)
                samples+=1
        assert all(c[b]==comb(2*r,b) for b in range(2*r+1))
        assert sum((b-r)**2*w for b,w in c.items())*2==r*4**r
    return samples

def table(k):
    # exact first-entry into [1,5] on this finite sample, label 4
    lookup={i:int(i==4) for i in range(1,6)}
    for i in range(6,2**(k+1)):
        path=[]
        while i not in lookup:
            path.append(i)
            i=step(i)
        for x in path: lookup[x]=lookup[i]
    return lookup

def test_flux():
    f=table(16)
    checked=0
    for m in range(3,12):
        for l in range(m+1,17):
            distance=sum(f[x]!=f[x>>(l-m)] for x in range(2**l,2**(l+1)))
            flux=Q()
            for j in range(m,l):
                flux+=Q(sum((1-2*f[x>>(j-m)])*(f[3*x+2]-f[x])
                            for x in range(2**j,2**(j+1))),2**(j+1))
            assert flux==Q(distance,2**l)
            checked+=1
    return checked

if __name__=='__main__': print('affine checks',columns(),'signed telescopes',test_flux())
