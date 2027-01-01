"""Exact cancellations, residue counts and tests against a nonconstant first-entry label."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from rotation_transfer_check import run,table

def edge(k,i):
    x,a=run(i,k)
    y,b=run(2*i+1,k+1)
    return (3**a,x),(3**b,y)

def pairs(k):
    waiting={}
    for i in range(1<<k):
        x,y=edge(k,i)
        if x==y:continue
        if waiting.get((y,x)):
            yield waiting[y,x].pop(),i,x,y
        else:waiting.setdefault((x,y),[]).append(i)

def next_row(row):
    out=Counter()
    for (d,c),w in row.items():
        e=c+(c%2)*d
        o=2*c+d-e
        out[d,e//2]+=w
        out[3*d,(3*o+1)//2]+=w
    return out

def test_rows(K):
    row=Counter({(1,0):1})
    for k in range(K+1):
        new=next_row(row)
        mass=Counter()
        for (d,c),w in row.items():
            assert 0<=c<d
            mass[d]+=w
        assert mass=={3**a:comb(k,a) for a in range(k+1)}
        if k<=12:
            net=Counter()
            for v in range(2**k):
                x,y=edge(k,v)
                net[y]+=1;net[x]-=1
            assert all(net[t]==new[t]-2*row[t] for t in set(net)|set(new)|set(row))
        tv=F(sum(max(0,w-2*row[q]) for q,w in new.items()),2**(k+1))
        bound=F(comb(k,k//2),2**(k+1))
        assert bound<=tv
        if k in (0,4,8,12,16,20):print(k,len(row),float(tv),float(bound))
        row=new

def low_tests():
    f=table(17)
    count=0
    for m in range(3,9):
        a=2**m
        for R in range(1,5):
            lhs=rhs=0
            for k in range(2*R):
                lhs+=F(2*R-1-k,2*R)*F(sum((1-2*f[x>>k])*(f[3*x+2]-f[x])
                    for x in range(a<<k,2*a<<k)),(2*a)<<k)
                rhs+=F(sum(f[x]!=f[x>>k] for x in range(a<<k,2*a<<k)),(2*R*a)<<k)
            assert lhs==rhs
            count+=1
    return count

if __name__=='__main__':
    for k in range(13): assert not list(pairs(k))
    print('first disjoint reversed pairs',list(pairs(13)))
    test_rows(20)
    print('weighted telescopes',low_tests())
