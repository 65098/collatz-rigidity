"""Rational finite checks of the one-period decomposition and sorted weights."""
from fractions import Fraction as F
from net_graph_check import rho

def S(x):
    v=3*x+1
    return v//(v & -v)

def check(n):
    r=rho(n)
    Q=len(r)
    assert Q==3**n
    values={x:r[x%Q]/x for x in range(1,2*Q,2)}
    assert sum(x*w for x,w in values.items())==Q
    orbit=set()
    for z in range(1,n+1,2):
        for _ in range(n+1):
            orbit.add(z)
            z=S(z)
    assert max(orbit)<2*Q
    # Independent bounded-source contribution, with exact path retention.
    from collections import defaultdict
    low=defaultdict(F)
    for b in range(1,2*Q,2):
        y=b
        w=F(1,b)
        for _ in range(n):
            w*=F(3*y,3*y+1)
            y=S(y)
        low[y]+=w
    assert all(v<=r[y%Q]/y for y,v in low.items())
    ordered=sorted(values.values(),reverse=True)
    m=len(orbit)
    a=sum(values[x] for x in orbit)
    assert a<=sum(ordered[:m])
    print(n,Q,m,*(f'{float(t/n):.6f}' for t in
          (sum(ordered),sum(ordered[:n]),sum(ordered[:n*n]),a)))
if __name__=='__main__':
    print('N Q orbit_size full/N topN/N topN2/N orbit/N')
    for n in range(1,9):
        check(n)
