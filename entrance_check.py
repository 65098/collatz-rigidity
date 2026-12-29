"""Exact checks of signed first-entrance transport. No infinite orbit oracle."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from net_graph_check import mass as raw_mass, step

mass = cache(raw_mass)

def hit(x, h, limit=10000):
    for _ in range(limit):
        if x <= h:
            return x
        x = step(x)
    raise ArithmeticError((x,h))

def charge(y):
    return mass(2*y) - mass(y) + (mass((2*y-1)//3) if y%3==2 else 0)

def flux(h, cap=None):
    d = defaultdict(Fraction)
    for z in range(h//2+1, h+1):
        d[z] += mass(2*z)
    for x in range(1,h+1,2):
        if step(x)>h:
            try:
                z = hit(step(x), h, 10000 if cap is None else cap)
            except ArithmeticError:
                if cap is None:
                    raise
                continue
            d[z] -= mass(x)
    return d

def push(d,h):
    out = defaultdict(Fraction)
    for z,w in d.items():
        out[hit(z,h)] += w
    return out

def check(a,b):
    d = flux(a)
    for y in range(a+1,b+1):
        d[hit(y,a)] += charge(y)
    p = push(flux(b),a)
    assert all(d[z]==p[z] for z in set(d)|set(p))
    assert push(push(flux(b),(a+b)//2),a)==p
    return len(p)

if __name__=='__main__':
    pairs = [(a,a+1) for a in range(1,257)] + [(a,b) for b in (64,255,1024,4096) for a in (1,2,5,17,31,b//2)]
    print('pairs, coordinates',len(pairs),sum(check(*pair) for pair in pairs))
    for h in (64,256,1024,4096):
        f=flux(h)
        t=flux(h,(h.bit_length()-1)//2)
        print(h,'total, negative, truncated excess',*(float(v) for v in (sum(f.values()),sum(max(-w,0) for w in f.values()),sum(t.values())-sum(f.values()))))

def layer(h,t):
    out = defaultdict(Fraction)
    for x in range(h+1,(h<<t)+1):
        y = x
        for j in range(1,t+1):
            y = step(y)
            if y<=h:
                if j==t:
                    out[y] += mass(x)
                break
    return out

def check_layer(h,t):
    left = layer(h,t)
    right = flux(h,t)
    right = defaultdict(Fraction,right)
    for y in range(h+1,(h<<(t-1))+1):
        try:
            z = hit(y,h,t)
        except ArithmeticError:
            continue
        right[z] += charge(y)
    assert all(left[z]==right[z] for z in set(left)|set(right))

if __name__=='__main__':
    cases = [(h,t) for h in (1,2,3,7,16,31,64,100) for t in range(1,8)]
    for h,t in cases:
        check_layer(h,t)
    print('layers',len(cases))
