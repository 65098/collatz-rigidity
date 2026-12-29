"""Integer checks only. Uses the shortcut map, no assumption of full convergence."""
from itertools import product
from math import isqrt

def step(x):
    return x//2 if x%2==0 else (3*x+1)//2

def run(x,t):
    a=0
    for _ in range(t):
        a+=x%2
        x=step(x)
    return x,a

def prefixes():
    n=0
    for r in range(9):
        for b in range(2**r):
            c,h=run(b,r)
            for d in (1,3,7,27):
                for i in (0,1,2,17,58):
                    assert run(2**r*d*i+b,r)==(3**h*d*i+c,h)
                    n+=1
    return n

def partitions():
    n=0
    for k in range(1,10):
        for mask in product([0,1],repeat=k-1):
            parts=[1]
            for e in mask:
                if e: parts.append(1)
                else: parts[-1]+=1
            for y in (2,17,61,200):
                x=3**k*y-1
                for p in parts:
                    assert (x+1)%3**p==0
                    v=(x+1)//3**p*2**p-1
                    assert run(v,p)==(x,p)
                    x=v
                assert x==2**k*y-1
                n+=1
    return n

def hit(x,B,D):
    for i in range(D+1):
        if x<=B: return i,x
        x=step(x)
    return None

def test(s,L):
    M=3**s
    d=3**L
    N=M//d
    k=N.bit_length()-1
    J=97*(M.bit_length()+1)//20
    mismatch=drop=selected=0
    for i in range(N):
        x=2**L*(N+i+1)-1
        y=d*(N+i+1)-1
        z=run(y,k)[0]
        drop+=z<x
        assert run(x,L+k)[0]==z
        selected+=hit(x,32,J+L) is not None
        for c in range(d):
            mismatch+=run(M+d*i+c,k)[0]!=z
    print(s,L,k,N,*(round(t,5) for t in (mismatch/M,drop/N,selected/N)))
if __name__=='__main__':
    print('prefix',prefixes(),'chains',partitions())
    print('s L k N mismatch_after_k below_start low32_by_deadline')
    for s in (7,9,11,12):
        for L in sorted({1,isqrt(s),s//2,s-1}):
            test(s,L)

def joint():
    # Couple each x to the ends of its nested ternary blocks.
    total=good=0
    for s in range(4,11):
        M=3**s
        L=isqrt(s)
        k=(3**(s-L)).bit_length()-1
        B=3**L-1
        J=97*(M.bit_length()+1)//20
        for x in range(M,2*M):
            total+=1
            end=run(x,k)[0]
            reps=[]
            for l in range(1,L+1):
                y=2**l*(x//3**l+1)-1
                if run(y,l+k)[0]!=end: break
                reps.append((l,y))
            else:
                good+=1
                for b in {1,B}:
                    h=hit(x,b,J)
                    for l,y in reps:
                        assert hit(y,b,J+l)==(None if h is None else (h[0]+l,h[1]))
    print('joint matches / total',good,total)
if __name__=='__main__': joint()
