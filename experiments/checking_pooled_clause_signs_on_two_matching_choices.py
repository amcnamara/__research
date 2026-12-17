"""Pooled clause tests at an actual address, with no unconstrained filler.

All six low-order signs are needed in the first dual calculation. The
second case uses three signs on two bits. --full compiles a signed pair
and checks the 32 simultaneous address substitutions on every raw clause.
"""
import sys
from collections import Counter
from itertools import combinations, product
from random import Random
from unittest.mock import patch

import checking_the_old_clauses_under_every_proposed_power_address as raw


def bit(t, s):
    return (t >> s) & 1


def chi(j, s):
    return (-1)**((j & s).bit_count() & 1)


def traces():
    # T(s) is the mod-two trace of a clause violation at shift s.
    # Convert its values to integers BEFORE taking a Walsh transform.
    for n in (3, 2):
        m = 1 << n
        terms = tuple(range(1, 7 if n == 3 else 4))
        shifts = (0, 3, 5, 6) if n == 3 else (0, 1, 2, 3)
        for t in range(8):
            def violation(e):
                return t == (e if n == 3 else (3*(e & 1) + 2*(e & 2)))
            assert sum(map(violation, shifts)) % 2 == 1 - (int(t & (7 if n == 3 else 3)).bit_count() & 1)
        seen = Counter()
        for tab in range(1 << m):
            coeff = {j:sum(bit(tab, t)*chi(j, t) for t in range(m)) for j in terms}
            assert sum(x*x for x in coeff.values()) <= m*m//4
            for s in range(m):
                if bit(tab, s):
                    continue
                count = sum(bit(tab, s ^ e) for e in shifts)
                seen[count % 2] += 1
                assert -4*sum(v*chi(j, s) for j,v in coeff.items()) == m*count
        print("trace assignments with V=0, by discrepancy", n, dict(seen))
    # A common single mask has uniform marginals, but cannot replace the pairs.
    tab = 1 << 1
    assert not any(bit(tab, s) for s in (0, 7))
    assert sum(bit(tab, s ^ e) for s in (0, 7) for e in (0, 3, 5, 6)) == 1
    assert all(sum(chi(j,s) for s in (0,7))==0 for j in (1,2,4))


def graph_with_choices(f):
    """Each new pair of pigeons has its own two holes and an upstream edge."""
    core = raw.graph(8)
    g = core.copy()
    links = 3, 4
    for j in range(f):
        a, b = 8+2*j, 9+2*j
        g.extend(((a, b, links[0]), (b, a, links[1])))
        links = a, b
    assert all(len(set(x)) == 3 for x in g)
    degree = Counter(v for row in g for v in row)
    assert max(degree.values()) == 4
    # The upstream edges connect the whole graph.
    reached = {0}
    for _ in g:
        reached |= {v for row in g if reached.intersection(row) for v in row}
    assert reached == set(degree)
    return core, g


def encoding(seed, paired, f=36):
    assert not paired
    rng = Random(seed)
    core, g = graph_with_choices(f)
    residual, special = raw.base(core)
    first = len(core)
    ids = list(range(5, 5 + 3*len(g)))
    n = ids[-1]
    G = [tuple(ids[3*i:3*i+3]) for i in range(len(g))]
    for ids_at_pigeon in G[:]:
        G.extend((-i,-j) for i,j in combinations(ids_at_pigeon,2))
    for h in range(len(g)-1):
        around = [ids[3*i+p] for i,row in enumerate(g) for p,v in enumerate(row) if v==h]
        G.extend((-i,-j) for i,j in combinations(around,2))
    marked = tuple(-(4+abs(i)) for i in special)
    assert G.count(marked) == 1
    G[G.index(marked)] = marked + (4,)
    G.extend((-4, i if j%3==0 else -i) for j,i in enumerate(ids))
    G.extend(signs for signs in product((1,-1),(2,-2),(3,-3)) if signs!=(1,2,3))
    # Keep both paddings of short clauses on a fixed zero name.
    old = [row for c in G for row in ([c] if len(c)==3 else [c+(1,),c+(-1,)])]
    assert all(len(set(map(abs,c)))==3 for c in old)
    columns = [rng.getrandbits(25) for _ in range(n+1)]
    val, mask = [0]*(n+1), [0]*(n+1)
    val[4] = 3
    for i in ids[::3]:
        val[i] = 3
    for i in ids[:3*first]:
        mask[i] = 1 << (i-5)
    start = ids[3*first]
    choices = [(i,i+1,i+3,i+4) for i in range(start,n,6)]
    # At activation zero the four local edges change together and the two
    # upstream edges stay at zero. Use the switch columns to clear graph rows.
    U = [columns[i]^columns[j]^columns[k]^columns[l] for i,j,k,l in choices]
    lift, rank = raw.combine(U)
    assert rank == 25
    for i in ids[:3*first]:
        for j in raw.early.ones(lift(columns[i])):
            for h in choices[j]:
                mask[h] ^= mask[i]
    for i in ids[3*first::3]:
        val[i] |= raw.SYN
    offset = raw.fold(columns[0])
    for i in ids[3*first::3]:
        offset ^= raw.fold(columns[i])
    folded, rank = raw.combine([raw.fold(col) for col in U])
    assert rank == 5
    for z in range(32):
        for j in raw.early.ones(folded(z ^ offset)):
            for h in choices[j]:
                val[h] ^= raw.PAIRS[z]
    return residual, columns, val, mask, old


def choices(full=False):
    seed = 875
    res, cols, val, mask, old = encoding(seed, False)
    assert raw.cubic(27,res)==(2930,3304,False)
    perm = list(range(len(val)))
    assert raw.check(old, perm, val, mask, res)==len(res)
    print("old bits, ternaries, residual, core rank", len(cols)-1,len(old),len(res),2930)
    with patch.object(raw,"encoding",encoding), patch.object(raw,"PAD",8192):
        if full:
            raw.signed(seed,False)
        else:
            V, M, data, G = raw.make(seed,False)
            assert raw.check(data[0],list(range(len(V))),V,M,G) == len(res)
            print("before outer gates, true address and used sites", data[2:])


if __name__ == "__main__":
    traces()
    choices("--full" in sys.argv)
