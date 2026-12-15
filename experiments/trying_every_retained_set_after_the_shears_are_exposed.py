"""All 16-bit retained sets chosen after the GF(4) permutations are public."""
from itertools import product
from math import comb


def times(a,b):
    shift = (b<<1) ^ (7 if b>=2 else 0)
    return (b if a&1 else 0) ^ (shift if a&2 else 0)


def cell(g,x,y):
    return 1<<(4*y+(x^times(g,y)))


def score(m):
    return 4*(m==1), (8>>m if m else 0)


def probe(T,g):
    # Three active x coordinates. Evaluate all 8 choices of the first
    # bit plane and either 8 independent or 1 repeated second plane.
    out = [0,0,0,0]
    for y in product(range(4),repeat=3):
        k = sum(bool(T&cell(g,x,v)) for x,v in enumerate(y))
        f = score(k)
        for i in range(2):
            out[i] += f[i]
        if all(v in (0,3) for v in y):
            for i in range(2):
                out[2+i] += f[i]*8
    return out


def check():
    # Cache by the three row masks, discarding the inactive x=3.
    tables = {}
    for x,y,z in product(range(16),repeat=3):
        row = [x,y,z]
        T = sum(cell(0,i,v) for i in range(3) for v in range(4) if row[i]>>v&1)
        result = probe(T,0)
        # Compare with independent Bernoulli retention in each complete fibre.
        ref = [0,0]
        for bits in product((0,1),repeat=3):
            n = 1
            for a,b in zip(row,bits):
                n *= a.bit_count() if b else 4-a.bit_count()
            for s,f in enumerate(score(sum(bits))):
                ref[s] += n*f
        assert ref==result[:2]
        tables[tuple(row)] = result
    best = [(-1,0)]*4
    deviations = [(-1,0)]*4
    visible = worst = 0
    for T in range(1<<16):
        n = T.bit_count()
        sums = [0]*4
        vals = []
        for g in range(4):
            key = tuple(sum(1<<v for v in range(4) if T&cell(g,x,v)) for x in range(3))
            scores = tables[key]
            visible = max(visible,scores[0])
            sums = [a+b for a,b in zip(sums,scores)]
            vals.append([a.bit_count() for a in key])
        # Check the Bessel inequality directly on all four shears.
        variance = sum((4*c-n)**2 for counts in vals for c in counts)
        assert variance <= 64*n-4*n*n
        worst = max(worst,variance)
        for i,s in enumerate(sums):
            best[i] = max(best[i],(s,T))
            # n/16 gives denominator 4*16^3 on both observables.
            ideal = sum(comb(3,j)*n**j*(16-n)**(3-j)*score(j)[i%2] for j in range(4))
            deviations[i] = max(deviations[i],(16*s-ideal,T))
    print("sets",1<<16,"visible",visible/256,"peak rows",worst)
    for name,(s,T),(diff,alt) in zip(("isol","force","same-isol","same-force"),best,deviations):
        print(name,s/1024,hex(T),"positive excess",diff/16384,hex(alt))
    assert visible==256 and best[0][0]<1024
    assert deviations[2][0]>deviations[0][0]


if __name__=="__main__":
    check()
