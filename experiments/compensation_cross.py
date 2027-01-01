"""Small-scale tests for the disjoint first entries 4/5. Ordinary steps."""
from math import log2, sqrt, pi, fsum
from cmath import exp

def entry(x, steps):
    for _ in range(steps):
        if x<=5: break
        x=3*x+1 if x%2 else x//2
    return x if x<=5 else 0

def support(n):
    a=log2(3)
    return [j for j in range(1,1+int(2**(n-sqrt(n)/4)))
            if abs(j*a-round(j*a))<=n**(-.25)/8]

def fourier(n):
    N=2**n
    a=[entry(x,8*(n+1)) for x in range(N,2*N)]
    assert set(a)<={0,3,4,5}
    def branch(k):
        edges=[(log2(1+j/N),int(y==k)-int(x==k)) for j,(x,y) in
               enumerate(zip([0]+a,a+[0])) if (x==k)!=(y==k)]
        def coef(m):
            if not m: return -fsum(t*w for t,w in edges)
            z=2j*pi*m
            return sum(w*exp(-z*t) for t,w in edges)/z
        return coef
    return branch(4),branch(5)

def test():
    print("n modes p4 p5 exact_same_shell_cov selected_cov cross_selected_cov p4_next")
    for n in [7,9,11,13,15]:
        f,g=fourier(n)
        h,_=fourier(n+1)
        modes=support(n)
        def cov(b):
            return 2*fsum((b(k)*g(k).conjugate()).real for k in modes)
        assert 0<=f(0)+g(0)<=1+1e-13
        print(n,len(modes),*(round(v,7) for v in (f(0),g(0),-f(0)*g(0),cov(f),cov(h),h(0))))
if __name__=='__main__': test()
