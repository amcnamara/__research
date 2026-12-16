"""Where the minimum occurs in the fixed-fraction comparison.

All cut bounds use integer and rational arithmetic. The quadrature is
for illustrating the asymptotic formula only.
"""
from fractions import Fraction as Q
from math import comb,sqrt,log2
from fixed_weight_responses_to_a_bounded_number_of_public_changes import optimum
from double_hits_against_the_best_parity_at_exact_distance import spectrum


def entropy(x):
    return -x*log2(x)-(1-x)*log2(1-x)


def limit(alpha,q):
    c=1-2*alpha
    beta=.5-sqrt(alpha*(1-alpha))
    t=sqrt(beta/(1-beta))
    hit=2**(1-1/q)-1 if q else 0
    if hit>=c:
        end=0
    elif hit<=t:
        end=beta
    else:
        end=hit*(c-hit)/(1-hit*hit)
    def logratio(x):
        return log2((c+sqrt(max(0,c*c-4*x*(1-x))))/(2*(1-x)))
    # x=end*(2u-u^2) also handles the square root at the endpoint.
    def integral(edge,n=2048):
        return sum(2*edge*(1-(u:=(i+.5)/n))*logratio(edge*(2*u-u*u))
                   for i in range(n))/n
    assert abs(integral(beta)-(1-entropy(beta)-entropy(alpha))/2)<1e-6
    return end,integral(end)


def check():
    cases=0
    for n in range(4,70,2):
        for q in range(1,n//2+1):
            v=optimum(n,2,q)[0]
            assert v==Q(n+4*comb(q,2),n*(n-1))
            cases+=1
    print('two changes',cases)
    for a in [Q(1,8),Q(1,4),Q(3,8)]:
        q0=limit(float(a),0)
        q2=limit(float(a),2)
        print(a,'limits',q0,q2)
        for n in [128,512,2048,8192]:
            r=int(a*n)
            b,j,_=optimum(n,r,0)
            c,w,_=optimum(n,r,2)
            assert c>=b>0
            def log(z):
                return log2(z.numerator)-log2(z.denominator)
            if a==Q(1,4):
                Y=spectrum(n,r)
                assert j>n//16
                if n>=2048:
                    k=n//20
                    low=Y[k]-2*Y[k+1]-Y[k+2]
                    assert 100*low>Y[k]>0
                    assert -min(Y)*2**(n//16-k)<4*Y[k]
                    assert c>=Q(low,2*Y[0])
                if n==8192:
                    assert 2**313*b<c<2**314*b
            if a==Q(3,8):
                assert w==0 and c==1-2*Q(comb(n-r,2),comb(n,2))
            print('  ',n,j,w,round(log(b)/n,6),round(log(c)/n,6))


if __name__=='__main__':
    check()
