"""Exact deconvolution and weak binary hidden-star checks."""
from fractions import Fraction as F
from itertools import product


def channel(n,r,x,z):
    return (1-r)/n+r*(x==z)


def physical():
    count = 0
    least = 341
    for k in range(4):
        bits = list(product(range(2), repeat=k))
        for demand in (0,1):
            weights = {}
            for u,s,t in product(bits,range(3),range(3)):
                x = F(1,3) + (int(s==(t+demand)%3)-F(1,3))/F(2,11)**2
                y = F(1,3) + (int(s==demand)-F(1,3))/F(2,11)
                b = F(5,2)**(k-sum(u))*F(-3,2)**sum(u)
                weights[u,s,t] = 341+x+b*(y-x)
                least = min(least,weights[u,s,t])
            for v,s,t in product(bits,range(3),range(3)):
                wanted = 341 + int((s-bool(any(v))*t-demand)%3==0)
                val = 0
                for (u,a,b),w in weights.items():
                    w *= channel(3,F(2,11),s,a)*channel(3,F(2,11),t,b)
                    for i,j in zip(u,v):
                        w *= channel(2,F(1,4),i,j)
                    val += w
                assert val == wanted
                count += 1
    assert least == F(71,4)
    return count,least


def soft():
    checked = 0
    for b,k in product([F(1,5),F(1,4),F(2,5)],range(2,6)):
        t=(1-b)/(1+b)
        w=2*t/(1+t*t)
        h=2*b/(1+b*b)
        for delta in (h**k/2, h**k, (1+h**k)/2):
            hidden = {}
            for z in product(range(2),repeat=k):
                j=sum(z)
                hidden[z]=((1+b)/(2*b))**k*((1-t*w)**(k-j)*(w-t)**j-delta*(-t)**j)
            assert (min(hidden.values()) >= 0) == (delta <= h**k)
            for x in product(range(2),repeat=k):
                rows = []
                for z,wt in hidden.items():
                    for i,j in zip(x,z):
                        wt *= channel(2,b,i,j)
                    rows.append(wt)
                assert sum(rows)/w**sum(x) == (1 if any(x) else 1-delta)
                checked += 1
    return checked


if __name__ == '__main__':
    rows, least = physical()
    print(f'{rows} exact spin factor rows, smallest hidden weight {least}, '
          f'{soft()} soft-clause reconstructions above, at and below the link threshold')
