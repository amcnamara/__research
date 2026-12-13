"""Distinct paired addresses with a published lift and an alternative short mode."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random

from check_majority_on_uniform_reached_regular_syndromes import exponent
from decode_affine_prism_by_all_incident_lines import proved_rate
from deterministic_tensor_lists_for_affine_prism_votes import BASE, TARGET
from near_uniform_protected_syndromes_by_affine_sampling import parameters


def rank(rows):
    piv = {}
    for tri in rows:
        x = sum(1 << v for v in tri)
        while x:
            i = x.bit_length()-1
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)


def small(yes):
    """The protected block, a free pair, and optionally a six-site mode switch."""
    sets = [list(range(6,18)), [20,21]] + ([[0,1,2,3,18,19]] if yes else [])
    rng = Random(98991)
    for _ in range(10000):
        fixed = [(0,1,4), (2,3,5)]
        free = [i for i in range(40) if all(i not in s for s in sets)]*3
        for x in fixed:
            for j in x:
                if j in free:
                    free.remove(j)
        rng.shuffle(free)
        rows = list(fixed)
        for s in sets:
            elems = s*3
            for x in fixed:
                for v in x:
                    if v in elems:
                        elems.remove(v)
            rng.shuffle(elems)
            while elems:
                rows.append((elems.pop(),elems.pop(),free.pop()))
        while free:
            rows.append((free.pop(),free.pop(),free.pop()))
        if any(len(set(x))!=3 for x in rows):
            continue
        if rank(rows)==40-len(sets):
            return rows
    raise AssertionError("seed did not realize the kernel")


def distinct(yes):
    rows = small(yes)
    assert len(rows)==40 and all(len(set(tri))==3 for tri in rows)
    cols = [sum(1<<i for i,row in enumerate(rows) if j in row) for j in range(40)]
    assert {c.bit_count() for c in cols}=={3}

    def syndrome(x):
        out = 0
        while x:
            out ^= cols[(x & -x).bit_length()-1]
            x &= x-1
        return out

    odd,free,mode = 4095<<6,3<<20,15^(3<<18)
    kernel = [0,odd,free,odd^free]
    if yes:
        kernel += [w^mode for w in kernel]
    assert all(not syndrome(w) for w in kernel)
    assert len(set(kernel)) == (1 << (40-rank(rows)))
    assert min(x.bit_count() for x in kernel if x>>6&1)==12 > 2*5
    assert min(x.bit_count() for x in kernel if x)==2

    def ball():
        for w in range(6):
            for xs in combinations(range(40),w):
                yield sum(1<<i for i in xs)

    multiplicity = Counter(map(syndrome,ball()))
    assert sum(multiplicity.values())==760099
    for b in (0,1):
        public = 15 ^ (b<<6)
        offset = syndrome(public)
        assert offset and public.bit_count()<=5
        targets = {public^v for v in kernel if (public^v).bit_count()<=10}
        assert all((v>>6&1)==b for v in targets)
        assert min(map(int.bit_count,targets))==(2 if yes else 4)+b
        pairs = {x for x in multiplicity if x^offset in multiplicity}
        assert 0 in pairs and offset in pairs
        default,real = set(),set()
        raw = 0
        for x in ball():
            for v in targets:
                if (x^v).bit_count()>5:
                    continue
                raw += 1
                (default if v&1 else real).add(syndrome(x))
        assert default | real == pairs
        assert bool(real & default)==bool(yes)
        assert raw == sum(multiplicity[x]*multiplicity[x^offset] for x in pairs)
        # The two printed rows have identical counts, despite unequal fibers.
        count = sum(x&1 for x in pairs)
        assert count==sum(x>>1&1 for x in pairs)
        freq = F(count,len(pairs))
        assert (freq+F(1,10)<F(9,20) if yes else freq-F(1,10)>F(9,20))
        print("mode, mark, reached, pairs, raw, common, first-check ones, frequency",
              yes,b,len(multiplicity),len(pairs),raw,len(default & real),count,freq)


def prices():
    d,m,_,_ = parameters(123,F(1,100))
    assert (d,m)==(20,649)
    eta = F(m,2**d)
    p = F(2,1027)
    eta0 = eta*F(1024,1027)
    assert eta0 < p and eta0+p < F(1,8) and F(21,64)*F(1024,1027)>F(1,4)
    delta = F(31,32)*2*TARGET*BASE**(d-2)
    tau,finite = proved_rate(delta,m,64*m)
    slack = F(1,50000)
    assert finite>eta+4*slack and 2*slack*1024/1027 < p-eta0
    # Discard shifts above the branch upper bound plus slack in N units.
    for first in (eta0,eta0+p):
        gap = exponent(F(1),first+slack)[0]-exponent(F(1),first)[1]
        assert gap>F(1,100000)
        print("limiting weight cap, separated exponents", float(first),float(gap))
    # Cost versus eta when at most slack times B chains are uncontrolled.
    assert (eta+F(1027,1024)*slack+2*slack)<finite
    # A fixed degree-three row sees two charges and one permanent zero.
    alt = (1-F(3,4)**3)/2
    tol = F(1,256)
    cut = F(101,256)
    assert alt==F(37,128) and alt+tol+F(1,10)<cut<F(1,2)-tol-F(1,10)
    print("list, real, charged fraction, marginal, TV slack",
          float(finite),float(eta),float(p),alt,cut-alt-tol-F(1,10))


if __name__=="__main__":
    prices()
    distinct(False)
    distinct(True)
