"""Radical-free Lagrange factors, realigned low-rank corrections, and label erasure."""
from fractions import Fraction
from itertools import product
from math import comb
from random import Random
from swap_shell_flags import echelon


def cardinal(nodes,v):
    out = [Fraction(1)]
    for t in nodes:
        if t != v:
            out = [(-t*a+b)/(v-t) for a,b in zip(out+[0],[0]+out)]
    return out


def check_promises():
    cells = list(product(range(2),range(3)))
    checked = 0
    for mask in range(1,1 << len(cells)):
        rel = [e for i,e in enumerate(cells) if mask >> i & 1]
        ln = {x:[b for a,b in rel if a==x] for x,y in rel}
        rn = {y:[a for a,b in rel if b==y] for x,y in rel}
        for x,y in rel:
            for z,w in product(range(3),range(2)):
                if z not in ln[x] or w not in rn[y]:
                    val = 0
                else:
                    ap,bp = cardinal(ln[x],z),cardinal(rn[y],w)
                    val = sum(a*(x**j) * b*(y**i)
                              for i,a in enumerate(ap) for j,b in enumerate(bp))
                assert val == int(z == y and w == x)
                checked += 1
    return checked


def rank(rows):
    return len(echelon(rows,len(rows[0]))[1]) if rows else 0


def label_bound():
    rng = Random(7163)
    checked = 0
    for H,p,q,r in [(6,2,2,2),(5,3,2,4),(8,2,3,1),(4,4,2,3)]:
        dim = H*p
        for rep in range(9):
            # Output span after the C-sites are merged. Repeated/support-restricted
            # samples include W containing whole tagged directions as well as generic W.
            w = [[rng.randint(-1,1) if rep%3==0 else int(j == rng.randrange(dim)) for j in range(dim)]
                 for _ in range(q*r)]
            rw = rank(w)
            defects = []
            for s in range(H):
                block = [[int(j==i+s*p) for j in range(dim)] for i in range(p)]
                loss = p+rw-rank(w+block)
                defects.append(loss)
                assert q*(p-loss) == q*(rank(w+block)-rw)
            assert sum(defects) <= rw <= r*q
            assert max(q*(p-t) for t in defects) >= q*(p-(r*q)//H)
            checked += 1
    return checked


def transpose_saving():
    checked = 0
    for p,q in product(range(1,6),repeat=2):
        d = min(p,q)
        rows = []
        for i,j in product(range(p),range(q)):
            vals = []
            for l,k in product(range(p),range(q)):
                identity = int(i==l and j==k)
                switch = int(i == k and j == l and i<d and j<d)
                vals.append(identity-switch)
            rows.append(vals)
        assert rank(rows) == p*q-comb(d+1,2)
        checked += 1
    return checked


def sign_merge():
    # Exhaust all sign choices, checking equality of mean squared norm before and after merging.
    rng = Random(1918)
    checked = 0
    for H in range(1,6):
        for _ in range(6):
            err = [[rng.randrange(-3,4) for _ in range(15)] for _ in range(H)]
            summed = sum(sum(sum(a*b for a,b in zip(row,signs))**2 for row in zip(*err))
                         for signs in product((-1,1),repeat=H))
            assert summed == (1 << H)*sum(z*z for part in err for z in part)
            checked += 1
    return checked


if __name__ == '__main__':
    print('rational local factor entries',check_promises())
    print('label quotient spaces, private savings, and sign means',
          label_bound(),transpose_saving(),sign_merge())
