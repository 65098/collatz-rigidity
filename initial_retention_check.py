"""Independent interval checks for the harmonic balance, via rational periodic sums."""
from fractions import Fraction as F
from net_graph_check import rho

def interval_data(k,blocks=20):
    r=rho(k)
    q=len(r)
    # Sum complete odd periods. Bound remaining centered sum via partial summation.
    prefix=F(0)
    bound=F(0)
    for x in range(1,2*q,2):
        prefix+=r[x%q]-1
        bound=max(bound,abs(prefix))
    assert not prefix
    # Exact rational intervals for each term via fixed point rounding.
    unit=10**17
    b=u=0
    for x in range(1,2*q*blocks,2):
        a=r[x%q]
        b+=((a.numerator-a.denominator)*unit)//(x*a.denominator)
        u+=(a.numerator*unit)//(x*(3*x+1)*a.denominator)
    err=bound/(2*q*blocks+1)
    return (F(b,unit)-err,F(b+blocks*q,unit)+err,F(u,unit),
            F(u+blocks*q,unit)+F(1,12*q*blocks)*(1+F(1,blocks)))

def main():
    # c = atanh(1/7)
    c=sum(F(1,(2*i+1)*7**(2*i+1)) for i in range(20))
    c_hi=c+F(49,48*41*7**41)
    last=None
    for k in range(9):
        lo,hi,u,v=interval_data(k)
        if last:
            a,b,s,t=last
            assert lo-b+s<=c_hi and hi-a+t>=c
        print(k,*(f'{float(z):.8f}' for z in (lo,hi,u,v,rho(k)[1%3**k]/4)))
        last=lo,hi,u,v
if __name__=='__main__':
    main()
