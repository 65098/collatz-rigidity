"""Finite parity-word checks and numerical ladder decomposition. No Lean certificates."""
from math import exp,log,fsum
from fractions import Fraction as F
from bisect import bisect_right
from merger_check import step

def direct(t,K):
    a=b=F()
    for j in range(2**(t+K-1)):
        x=6*j+2
        r=p=h=F(1)
        for i in range(1,t+K+1):
            r*=F(3 if x%2 else 1,2)
            p=max(p,r)
            if i==t: h=p
            x=step(x)
        a+=2/p
        b+=max(0,4/p-2/h)
    return a/(6*2**(t+K-1)),(a-b)/(6*2**(t+K-1))

def ladder(tmax,K):
    # Natural logs. First step even. Initial peak either at zero or strictly positive.
    l2,l3=log(2),log(3)
    def walk(rows,positive,forced):
        state={0:1.}
        yield [(0.,1.)]
        for i in range(1,rows+1):
            tmp={}
            for j,w in state.items():
                for bit in (0,1):
                    if forced and i==1 and bit: continue
                    k=j+bit
                    if (k*l3>i*l2)==positive:
                        tmp[k]=tmp.get(k,0.)+w*(1 if forced and i==1 else .5)
            state=tmp
            yield [(k*l3-i*l2,w) for k,w in state.items()]
    # Positive reversed prefixes at the record, negative suffixes after it.
    neg=list(walk(max(tmax,K),False,False))
    first=list(walk(tmax,False,True))
    down=[fsum(w for x,w in row) for row in neg]
    law=[];record=[1.]
    for j,row in enumerate(walk(max(tmax,K),True,False)):
        if j<=K:
            law.extend((x,w*down[K-j]) for x,w in row)
        if j<tmax:
            # reversed prefix ends with forced downward step, which must stay positive
            record.append(fsum(w*exp(l2-x) for x,w in row if x>l2))
    law.sort()
    assert abs(fsum(w for x,w in law)-1)<1e-11
    xs=[x for x,w in law]
    # suffix sums avoid cancellation for rare records
    s=[0.]*(len(law)+1); e=s.copy()
    for i in reversed(range(len(law))):
        x,w=law[i]
        s[i]=s[i+1]+w
        e[i]=e[i+1]+w*exp(-x)
    def evaluate(t):
        def tab():
            for j in range(t+1):
                if not record[j]:continue
                for drop,w in (first if j==0 else neg)[t-j]:
                    i=bisect_right(xs,-drop)
                    h=bisect_right(xs,l2-drop)
                    v=exp(-drop) if i<len(xs) else 0.
                    inv=1-s[i]+v*e[i]
                    loss=s[i]-s[h]+v*(2*e[h]-e[i])
                    yield w*record[j]*inv/3,w*record[j]*loss/3
        a,b=zip(*tab())
        return fsum(a),fsum(b)
    return evaluate

def tests():
    for t in range(1,7):
        for K in range(1,7):
            assert all(abs(x-y)<1e-12 for x,y in zip(direct(t,K),ladder(t,K)(t)))
    for m in list(range(2,75))+[1024,4001,16384]:
        for_test=range(2,4*m,6)
        for t in range(1,10):
            d=3*2**t
            marked=set()
            for z in range(2,d,6):
                x=z;s=d;lo=hi=10**30
                for i in range(t+1):
                    lo=min(lo,max(0,(2*m-x+s-1)//s))
                    hi=min(hi,max(0,(4*m-x+s-1)//s))
                    s=s*(1+2*(x%2))//2
                    x=step(x)
                assert abs(hi-2*lo)<=1
                marked.update(z+d*j for j in range(lo,hi))
            brute=set()
            for y in for_test:
                x=peak=y
                for _ in range(t):
                    x=step(x)
                    peak=max(peak,x)
                if 2*m<=peak<4*m: brute.add(y)
            assert marked==brute
if __name__=='__main__':
    tests()
    a=log(2)/log(3)
    q=exp(-a*log(2*a)-(1-a)*log(2*(1-a)))
    print('q',q)
    calc=ladder(256,700)
    print('t, 2*kappa_(t+700), W_t coefficient, deficit, truncation bound for deficit')
    for t in (1,2,3,5,10,20,40,80,160,256):
        l,d=calc(t)
        print(t,*(f'{v:.12g}' for v in (l,l-d,d,q**(t+700)/3)))
