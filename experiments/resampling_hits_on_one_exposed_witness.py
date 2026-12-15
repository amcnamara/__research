"""Exact couplings and adversarial intersections after the maps are public."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, log

U = 8
ALL = (1<<U)-1


def exposed(q,h,bad=False):
    # Each distinct pair collides at most three times in the first bank.
    # For a hostile bank the bottom bit is lost in EVERY row.
    masks = [6]*h if bad else ([6,6,5,5,0]+[7]*h)[:h]
    return [[x&mask for x in range(U)] for mask in masks]


def law(q,rows):
    pop = Counter({ALL:1})
    for table in rows:
        levels = Counter({ALL:q-len(set(table))})
        for val in set(table):
            levels[sum(1<<x for x,b in enumerate(table) if b!=val)] += 1
        after = Counter()
        for t,c in pop.items():
            for s,n in levels.items():
                after[s&t] += c*n
        pop = after
    assert sum(pop.values())==q**len(rows)
    return pop


def reroll(q):
    # Exact one-row joint law for original y surviving and y surviving after
    # conditioning on x. Compare to drawing a uniform b excluding A(x).
    cases = {}
    for a,b in ((0,0),(0,1)):
        dist = Counter()
        for r in range(q):
            for s in range(q-1):
                v = (s+(s>=a)) if r==a else r
                assert v!=a
                dist[r!=b,v!=b]+=1
        assert sum(dist.values())==q*(q-1)
        cases[a==b] = [sum(c for bits,c in dist.items() if (bits[z] if z<2 else all(bits)))
                       for z in range(3)]
    return cases


def tv(w,v):
    return sum(abs(a-b) for a,b in zip(w,v))/2


def run(q,k,bad=False):
    h = round(log(k/U)/log(1-1/q))
    rows = exposed(q,h,bad)
    pop = law(q,rows)
    p = F(q-1,q)**h
    c = reroll(q)
    maxhits = 0
    for x,y in product(range(U),repeat=2):
        if x==y:
            continue
        r = sum(row[x]==row[y] for row in rows)
        maxhits = max(r,maxhits)
        a,b,both = [F(c[True][j]**r*c[False][j]**(h-r),(q*(q-1))**h)
                    for j in range(3)]
        assert a==p and b==F(q-2,q-1)**(h-r)
        assert both==p*(1-F(1,(q-1)**2))**(h-r)
        assert a+b-2*both <= p*F(h-r,(q-1)**2)+b*F(r,q)
        assert b*p==F(sum(n for s,n in pop.items() if (s>>x)&(s>>y)&1),q**h)
    chosen = [(s,n) for s,n in pop.items() if s.bit_count()==k and n]
    total = sum(n for _,n in chosen)
    if bad:
        assert not total and maxhits==h
        print("never separated, impossible count",k)
        return
    assert maxhits<=3 and total
    hardest = (0,0)
    for t in range(1<<U):
        m = t.bit_count()
        actual = [F(sum(n for s,n in chosen if (s&t).bit_count()==j),total)
                  for j in range(k+1)]
        uniform = [F(comb(m,j)*comb(U-m,k-j),comb(U,k)) for j in range(k+1)]
        bernoulli = [F(comb(k,j)*m**j*(U-m)**(k-j),U**k) for j in range(k+1)]
        diff = tv(actual,uniform)
        assert tv(actual,bernoulli)<=diff+F(k*(k-1),2*U)
        hardest = max(hardest,(diff,t))
    print("q,k,h,c",q,k,h,maxhits,"mass",round(float(F(total,q**h)),7),
          "worst T",hardest[1],"variation",round(float(hardest[0]),8))
    return hardest[0]


if __name__=="__main__":
    for count in (1,2,3):
        vals = [run(q,count) for q in (16,64,256)]
        assert all(x>=y for x,y in zip(vals,vals[1:]))
    run(16,3,True)
