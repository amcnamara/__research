"""Verify oriented meridian-frame transport and phase localization."""

from collections import Counter
from itertools import product
from random import Random

from cable_field_filters import torus_representations
from genus_one_whitehead import counts_for_cap, pattern_table
from unmarked_icosahedral_fillings import powers, table


def main():
    _, _, group, one = table()
    cyclic = powers(group, one)
    c = next(x for x in range(60) if len(cyclic[x]) == 3)
    inverse = [values[-1] for values in cyclic]
    def conjugate(g, v):
        return group[group[g][v]][inverse[g]]
    def ordinary(g):
        return conjugate(g, c)
    reference = {ordinary(g):g for g in range(60)}
    colors = sorted(reference)

    def crossing(w, i, positive):
        v = w[:]
        e, a = v[i]
        f, b = v[i+1]
        if positive:
            over = conjugate(b,cyclic[c][f%3])
            v[i],v[i+1] = (f,b),(e, group[group[inverse[over]][a]][cyclic[c][f%3]])
        else:
            over = conjugate(a,cyclic[c][e%3])
            v[i],v[i+1] = (f,group[group[over][b]][cyclic[c][-e%3]]),(e,a)
        return v

    def phase(w):
        out = 0
        for eps,g in w:
            shift = group[inverse[reference[ordinary(g)]]][g]
            out += eps * cyclic[c].index(shift)
        return out%3

    rng = Random(131)
    for _ in range(1200):
        w = [(rng.choice((-1,1)),rng.randrange(60)) for _ in range(3)]
        assert crossing(crossing(w,0,True),0,False) == w
        left = crossing(crossing(crossing(w,0,True),1,True),0,True)
        right = crossing(crossing(crossing(w,1,True),0,True),1,True)
        assert left == right

    probes = Counter()
    for u in colors:
        for v in (u,inverse[u]):
            w = [(1,reference[u]),(1,reference[v])]
            out = crossing(crossing(w,0,True),0,True)
            assert [ordinary(g) for _,g in out] == [u,v]
            expected = 0 if u == v else 1
            assert phase(out) == expected
            probes[expected] += 1

    # Both diagrams close to a (2,5) torus knot, with possible mirroring.
    braid_hist = Counter()
    plat_hist = Counter()
    for v in colors:
        w = [(1,reference[c]),(1,reference[v])]
        out = w
        for _ in range(5):
            out = crossing(out,0,True)
        if [ordinary(g) for _,g in out] == [c,v]:
            braid_hist[phase(out)] += 1
        w = [(1,reference[c]),(-1,reference[c]),(-1,reference[v]),(1,reference[v])]
        out = w
        for _ in range(5):
            out = crossing(out,1,True)
        final = [ordinary(g) for _, g in out]
        if final[0] == final[1] and final[2] == final[3]:
            plat_hist[phase(out)] += 1
    assert braid_hist[0] == plat_hist[0] == 1
    assert sorted(braid_hist.values()) == sorted(plat_hist.values()) == [1,6]

    # An orbit-permuting Rub lift may come with any unknown phases; localization
    # must work independently of them, including off the three chosen orbits.
    def compose(a,b):
        return [(b[j][0],(v+b[j][1])%3) for j,v in a]
    def invert(a):
        result = [None]*len(a)
        for i,(j,v) in enumerate(a):
            result[j] = (i,-v%3)
        return result
    def comm(a,b):
        return compose(compose(compose(a,b),invert(a)),invert(b))

    n = 13
    def shifted(perm):
        return [(j,rng.randrange(3)) for j in perm]
    for _ in range(400):
        t = shifted([0,1,2,4,5,3,6,7,8,9,10,11,12])
        t[:3] = [(0,0),(1,0),(2,1)]
        s = shifted([1,2,0]+list(range(3,n)))
        phase_only = comm(t,s)
        assert all(i == j for i,(j,_) in enumerate(phase_only))
        vals = [x[1] for x in phase_only]
        assert len(set(vals[:3])) == 3
        i,j = next((i,j) for i,j in product(range(n), repeat=2) if vals[i] != vals[j])
        k,l = next((k,l) for k,l in product(range(n),repeat=2)
                   if k<l and k not in (i,j) and l not in (i,j) and vals[k]==vals[l])
        perm = list(range(n))
        perm[i],perm[j],perm[k],perm[l] = j,i,l,k
        d = comm(phase_only,shifted(perm))
        assert all(a == b for a,(b,_) in enumerate(d))
        assert {a for a,(_,b) in enumerate(d) if b} == {i,j}
        assert sum(b for _,b in d)%3 == 0
    ptable = pattern_table(group,cyclic,one)
    torus = torus_representations(2,5,group,cyclic,one)
    for witnesses in range(25):
        nsolutions = 6*witnesses
        for hist in ((1,nsolutions,0),(1,0,nsolutions)):
            marked, closed = counts_for_cap(hist,0,torus,group,cyclic,one,ptable)
            assert marked == 15+360*witnesses
            assert closed == 1+20*(2*nsolutions+nsolutions**2+2*nsolutions**3)
    print('1,200 mixed-sign braid and inverse checks; 40 actual phase probes',dict(probes))
    print('T(2,5) longitude histograms, ordinary braid and oriented four-plat:',
          dict(braid_hist),dict(plat_hist))
    print('400 orbit localizations; 50 marked/closed group-table counts')


if __name__ == '__main__':
    main()
