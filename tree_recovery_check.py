"""Exact shortcut-layer and compressed odd-edge checks. No asymptotic inference."""
from fractions import Fraction as F
from functools import cache
from net_graph_check import rho, mass

@cache
def m(x):
    return mass(x)

def parents(y):
    yield 2*y
    if y%3==2:
        yield (2*y-1)//3

def q(y):
    return sum(m(x) for x in parents(y))-m(y)

def shortcut():
    layer={2}
    total=m(2)
    for t in range(1,25):
        nxt={x for y in layer for x in parents(y) if x!=1}
        value=sum(m(x) for x in nxt)
        diff=sum(q(y) for y in layer)-(m(1) if t==1 else 0)
        assert value-total==diff
        print(t,len(layer),round(float(total),7),round(float(diff),7))
        total,layer=value,nxt

def v(k,y):
    r=rho(k)
    return r[y%len(r)]/y

def compressed(k,y):
    # Sum the infinite series via periodic numerators, retaining the root loop.
    period=2*3**k
    block=F(0)
    for a in range(1,period+1):
        if ((1<<a)*y)%3==1:
            x=((1<<a)*y-1)//3
            block+=v(k,x)*F(3*x,3*x+1)
    return block/(1-F(1,1<<period))

def test():
    count=0
    for k in range(5):
        for y in range(1,100,2):
            assert compressed(k,y)==v(k+1,y)
            count+=1
    print('odd recursions',count)
    for k in range(1,8):
        root=v(k,1)-F(3,4)*v(k-1,1)
        assert root>=0
        print('root',k,float(root))
if __name__=='__main__':
    shortcut()
    test()
