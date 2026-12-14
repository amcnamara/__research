"""Exhaustive local control and true tori, including all variable comparisons.

All three-color tori, and optionally all other records, are mapped into a
common random affine chart. No underlying literal or packet grouping enters
the reader. The generating chart is retained separately to audit the rows.
"""
from collections import Counter
from itertools import product
from random import Random
import sys

from check_both_charges_after_every_conflict_pair_is_erased import restricted
from check_signed_pool_walks_on_normalized_token_forms import masks
from check_the_short_packets_on_the_signed_profile_collision import embed
from dense_checks_on_numbered_demand_intervals import Dense
from exact_normalized_diagonals_by_three_block_marginals import marginals, shift
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from shared_integer_from_numbered_cubic_tables import Space
from ternary_conservation_from_untyped_diagonal_planes import matches, numbered, recover
from two_numbered_demand_kernels_from_signed_streams import projected


def honest(b,i,rows):
    y = (i-b)%3
    w = [0,b]+[int(j==i) for j in range(3)]+[int(j==y) for j in range(3)]+[0]*3
    out = [u for v in w[1:] for u in (v^1,v)]
    for row in rows:
        a = sum(w[abs(j)]<<k for k,j in enumerate(row))
        miss = sum(int(j<0)<<k for k,j in enumerate(row))
        assert a!=miss
        out.extend(int(j==a) for j in range(8) if j!=miss)
    return out


def one_gate():
    rows = shift(3)
    words = [honest(b,i,rows) for b,i in product(range(2),range(3))]
    simple = [sum((v^w[0])<<(i+1) for i,v in enumerate(w[1:]))^w[0]
              for w in zip(*words,strict=True)]
    for label,f in (("normalized",marginals(rows)),("legal",simple)):
        h = Counter(f)
        x,y = f[3:9:2],f[9:15:2]
        tags = {v for v,n in h.items() if n==5 and h[v^1]==1}
        assert tags==set(x+y)
        t = f[1]
        weak = matches(h,tags,[t&-2],omit_miss_test=True)
        exact = matches(h,tags,[t&-2])
        for b in range(2):
            a = t^1^b
            assert exact[a]=={tuple(sorted((x[i],y[i-b]))) for i in range(3)}
            assert len(weak[a])==(15 if label=="legal" else 3)
        print(label,len(f),len(h),[len(s) for s in weak.values()],
              [len(s) for s in exact.values()])


def torus(q,seq,p,ctrl,rng):
    """Respect the physical edge of a fixed comparison, even inside a packet."""
    fixed = [i for i,x in enumerate(seq) if abs(x)==p.last]
    k = (p.sign^int(seq[fixed[0]]<0)) if len(fixed)==1 else 0
    d = Demands(k,spread=len(seq)-2,segments=0)
    pins = list(d.source)
    if len(fixed)!=1:
        d.last = d.new(0)
        d.rows[9] = (d.last if k else -d.last,3,4)
        d.L += 2
    elif fixed[0]!=len(seq)-1:
        i = fixed[0]
        j = pins[i]
        rename = {j:d.last,d.last:j}
        d.rows = [tuple(rename.get(abs(x),abs(x))*(1 if x>0 else -1)
                        for x in row) if o else row
                  for row,o in zip(d.rows,d.where,strict=True)]
        d.pin = {v:rename.get(h,h) for v,h in d.pin.items()}
        pins[i],pins[-1] = pins[-1],pins[i]
    constants = {pins[i]:p.sign^int(seq[i]<0) for i in fixed}
    forms,_,indices,x = restricted(d,rng.getrandbits(64),fixed=constants)
    def keep(j):
        owner = d.owner[j//2+1] if j<2*d.n else d.where[(j-2*d.n)//7]
        return owner and owner[0]==q
    labels = [f for f,j in zip(forms,indices,strict=True) if keep(j)]
    targets = [(x[j],ctrl[abs(i)]^int(i<0))
               for j,i in zip(pins,seq,strict=True) if j not in constants]
    return embed(labels,targets,rng)


def printed(p,seed,*,full=True):
    """Aggregate the encountered columns. The second return is verifier data."""
    rng = Random(seed)
    ctrl = {i:rng.getrandbits(159) for i in range(1,p.start)}
    if full:
        out,log = masks(p,seed+1)
        rg = Random(seed+1)
        ctrl.update({(j+1)//2:rg.getrandbits(159) for j in p.ids})
        h = Counter(out)
        assert sum(h.values())==log['total']
    else:
        h = Counter()
        for i in range(6,p.last):
            h[ctrl[i]] = h[ctrl[i]^1] = 61
    h[ctrl[1]] = h[ctrl[1]^1] = 4
    for i in range(p.last+1,p.start):
        h[ctrl[i]] = h[ctrl[i]^1] = 2
    # Constant labels of the header. Seven padding exclusions, two marker
    # clauses, the unit, then tautologies. Each literal has both rails.
    for v in (0,1):
        h[v] += 4
    h[0] += 7*6+2*5+6+5*(p.start-p.last-1)
    h[1] += 8
    if len(p.header)!=10+p.start-p.last-1:
        h[0] += 6
        h[1] += 1
    for q,seq,_ in p.packets:
        if full or q==3:
            h.update(torus(q,seq,p,ctrl,rng))
    keys = list(h)
    rng.shuffle(keys)
    return {x:h[x] for x in keys},ctrl


def same(left,right,q,ids):
    def rank(rows):
        basis = Space(q,ids)
        for r in rows:
            basis.add(r)
        return len(basis.rows)
    assert rank(left)==rank(right)==rank(left+right)


def coupled(p,seed,joiner,full):
    h,ctrl = printed(p,seed,full=full)
    stats = {}
    rows = recover(h,joiner=joiner,stats=stats)
    packets = [(q,a) for q,a,_ in p.packets]
    if full:
        assert sum(h.values())==p.sizes()[2]
    expected = sum(200 for q,a in packets if q==3)
    assert stats["planes"]==expected
    assert stats["shifts"]==sum(len(a)-sum(abs(x)==p.last for x in a)
                                 for q,a in packets if q==3)
    print("source",p.sign,len(p.pools),full,stats)
    names = {ctrl[(j+1)//2]:j for j in p.ids}
    for bit in (0,1):
        seen = list(numbered(rows,3,names,ctrl[1],bit))
        goal = projected(packets,p.last,p.sign,bit,p.ids)[3]
        same(seen,goal,3,p.ids)
        print("same ternary span",bit,len(goal),sum(len(r) for r in seen))


if __name__=="__main__":
    one_gate()
    coupled(Dense({3:[(1,)],5:[(1,)]},1),76112,sys.argv[1],True)
    coupled(Dense({3:[(1,-1),(0,-1)],5:[(1,0)]},0),76116,sys.argv[1],False)
