"""Exact empty-set tests and coherent erasure plans from signed clauses.

Use Fraction for probabilities, hence for squared amplitudes before the
last Walsh sum. No exponentially large masks in read() or transport().
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, sqrt
from random import Random

import networkx as nx
import numpy as np

from original_clause_interference import report
from preparing_a_verified_witness_from_the_signed_public_input import (
    Public, clock, emit, forced, indexed, recover, unit_solution,
)

HALF, THREE = F(1,2), F(3,4)


def surrogate(k):
    """Replace log2(4/3), preserving all comparisons with integer cuts."""
    lo, hi = F(0), F(1)
    for j in range(1,k+1):
        a = 2*j - (3**j).bit_length()
        assert 3**j * 2**a < 4**j < 3**j * 2**(a+1)
        lo, hi = max(lo,F(a,j)), min(hi,F(a+1,j))
    assert lo < hi
    return (lo+hi)/2


def transport(q, target):
    """Absence factors of independent flags on arcs. Column -1 is discard."""
    c = surrogate(sum(p == THREE for p in q.values()))
    assert set(q.values()) <= {HALF,THREE}
    den = c.denominator
    rows = {i:den if p == HALF else c.numerator for i,p in q.items()}
    g = nx.DiGraph()
    for i,k in rows.items():
        g.add_edge('s',('i',i),capacity=k)
    for j,ns in target.items():
        g.add_edge(('j',j),'t',capacity=den)
        for i in ns:
            g.add_edge(('i',i),('j',j),capacity=den)
    goal = den*len(target)
    value,f = nx.maximum_flow(g,'s','t',flow_func=nx.algorithms.flow.edmonds_karp)
    if value != goal:
        return None

    # Balance the table, then remove even cycles with alternating increments.
    tree = nx.Graph()
    for i,k in rows.items():
        left = ('i',i)
        unused = k-f['s'][left]
        if unused:
            tree.add_edge(left,('j',-1),x=unused)
        for right,x in f[left].items():
            if x:
                tree.add_edge(left,right,x=x)
    while not nx.is_forest(tree):
        cycle = nx.find_cycle(tree)
        delta = min(tree.edges[e]['x'] for e in cycle[::2])
        for j,e in enumerate(cycle):
            tree.edges[e]['x'] += delta if j%2 else -delta
            if not tree.edges[e]['x']:
                tree.remove_edge(*e)
    # Replace each positive arc by its exact multiplicative value.
    result = {}
    for left,right in list(tree.edges):
        if left[0]=='j':
            left,right = right,left
        tree.remove_edge(left,right)
        side = nx.node_connected_component(tree,left)
        orient = 1
        if ('j',-1) in side:
            side = nx.node_connected_component(tree,right)
            orient = -1
        ratio = prod((q[i] if label=='i' else 2 for label,i in side),start=F(1))
        result[left[1],right[1]] = ratio**orient
        tree.add_edge(left,right)
    assert all(0 < v < 1 for v in result.values())
    for i,p in q.items():
        assert prod(v for (a,_),v in result.items() if a==i)==p
    for j in target:
        assert prod(v for (_,b),v in result.items() if b==j)==HALF
    return result


def false(t, word):
    return word[abs(t)]==int(t<0)


def read(rows):
    """Parse either balanced degree four or plain degree five targets."""
    counts = Counter(t for row in rows for t in row)
    targets = sorted(i for i in set(map(abs,counts))
                     if counts[i]+counts[-i]==5 or counts[i]==counts[-i]==2)
    assert targets and 1 not in targets
    others = set(map(abs,counts)) - set(targets)
    bare = []
    by_target = {l:defaultdict(list) for l in targets}
    for row in rows:
        hit = [t for t in row if abs(t) not in others]
        if not hit:
            bare.append(row)
            continue
        z, = hit
        controls = tuple(sorted((t for t in row if t!=z),key=abs))
        by_target[abs(z)][tuple(map(abs,controls))].append((controls,z))
    recovered, = (w for pin in (0,1) if (w:=unit_solution(bare,pin)) is not None)
    assert set(recovered)==others
    q, demand, word = {},{},dict(recovered)
    for l,groups in by_target.items():
        demand[l] = set()
        pinned = set()
        for group in groups.values():
            pinned.update(int(z>0) for ctrl,z in group if all(false(t,recovered) for t in ctrl))
            if len(group)==1:
                source = group[0][0]
                q[source] = THREE
            else:
                (ctrl,z),(other,u) = group
                common, = set(ctrl)&set(other)
                assert u == -z and set(ctrl)-{common} == {-t for t in other if t!=common}
                source = (common,)
                q[source] = HALF
            assert source not in demand[l]
            demand[l].add(source)
        word[l], = pinned
    support = [abs(t) for name in q for t in name]
    assert len(set(support))==len(support)
    assert all(any(not false(t,word) for t in row) for row in rows)
    return q,demand,word


def print_case(demand,quarter,sign):
    """Only the printer has the incidence chart and the unsigned orientations."""
    k = len(demand)
    sites = sorted(set().union(*demand))
    need = len(sites)*(1+quarter) + 1
    old = emit(max(4,(need+2)//3,k),sign)
    w,old_groups = recover(old)
    rows = [c for c in old if all(abs(t) in w for t in c)]
    core_degree = Counter(abs(t) for c in rows for t in c)
    pool = [v if not w[v] else -v for v in w if v!=1 and core_degree[v]>=6]
    helper = pool.pop()
    literals = {i:(pool.pop(),pool.pop()) if quarter else (pool.pop(),) for i in sites}
    rng = Random(376)
    for (l,_,_),ns in zip(old_groups,demand):
        z = rng.choice([-l,l])
        for i in ns:
            if quarter:
                a,b = literals[i]
                rows.append((-a,b,-z) if i%5==4 else (a,b,z))
            else:
                a, = literals[i]
                rows.extend([(a,helper,z),(a,-helper,-z)])
    renaming = list(set(abs(t) for c in rows for t in c)-{1})
    rng.shuffle(renaming)
    perm = {1:1,**dict(zip(renaming,range(2,len(renaming)+2)))}
    rng.shuffle(rows)
    return tuple(tuple(perm[abs(t)]*(1 if t>0 else -1) for t in rng.sample(row,3))
                 for row in rows)

def probability(bits,qs):
    return prod((1-p if z else p for z,p in zip(bits,qs,strict=True)),start=F(1))


def conditional(bits,qs):
    """Forward and inverse controlled rotations for flags with prescribed OR."""
    if not any(bits):
        return F(1)
    weight = F(1)
    need = True
    for i,z in enumerate(bits):
        nonzero = 1-prod(qs[i:]) if need else F(1)
        fire = (1-qs[i])/nonzero
        assert 0<=fire<=1
        weight *= fire if z else 1-fire
        need &= not z
    assert not need
    return weight


def term(s,k):
    return -1 if (s&k).bit_count()%2 else 1


def table(q,demand,arcs):
    """Small independent contraction of the two controlled preparation orders."""
    rows,cols = list(q),list(demand)
    p = defaultdict(F)
    active = defaultdict(F)
    allowed = set()
    if arcs is None:
        # Repeated pair. All nonempty triggers choose a uniform nonempty label.
        assert len(rows)==2 and len(cols)==4 and all(set(ns)==set(rows) for ns in demand.values())
        for t in range(4):
            mass = F(1,4)
            active[t] = mass
            for s in (range(1,16) if t else [0]):
                z = mass/(15 if t else 1)
                p[s] += z
                assert z == (F(3,4*15)/3 if s else F(1,4))
                allowed.add((t,s))
    else:
        order = list(arcs)
        for bits in product((0,1),repeat=len(arcs)):
            packed = dict(zip(order,bits))
            z = probability(bits,list(arcs.values()))
            byrow = F(1)
            t = 0
            for i,row in enumerate(rows):
                edges = [k for k in order if k[0]==row]
                b = [packed[k] for k in edges]
                t |= int(any(b))<<i
                byrow *= (1-q[row] if any(b) else q[row])*conditional(b,[arcs[k] for k in edges])
            bycol = F(1)
            s = 0
            for j,col in enumerate(cols+[-1]):
                edges = [k for k in order if k[1]==col]
                b,qs = [packed[k] for k in edges],[arcs[k] for k in edges]
                if col==-1:
                    bycol *= probability(b,qs)
                else:
                    s |= int(any(b))<<j
                    bycol *= HALF*conditional(b,qs)
            assert byrow==bycol==z
            active[t]+=z
            p[s]+=z
            allowed.add((t,s))
        assert len(p)==2**len(cols) and set(p.values())=={HALF**len(cols)}
    for t in range(2**len(rows)):
        assert active[t]==probability([(t>>i)&1 for i in range(len(rows))],list(q.values()))
    return p,allowed


def signed(rows,sign):
    """Costly verification on small fixtures. No access to the generator chart."""
    q,demand,word = read(rows)
    assert word[1]==sign
    n = len(word)
    base = Public(n)
    b,answers = forced(base,base.mask(rows),0)
    assert b==sign and answers[sign][1]==tuple(word[i] for i in range(1,n+1))
    assert answers[1-sign][0]=='empty'
    arcs = transport(q,demand)
    p,allowed = table(q,demand,arcs)
    cols = list(demand)
    size = len(p)
    w = sum(word[i]<<j for j,i in enumerate(cols))
    targets = [c for c in rows if any(abs(t) in demand for t in c)]
    ctrl = sorted(set(abs(t) for c in targets for t in c)-set(cols))
    axes = cols+ctrl
    raw = indexed(axes,targets)
    counts = Counter()
    exposure = Counter()
    seen = set()
    for x in range(2**len(ctrl)):
        u = {i:(x>>j)&1 for j,i in enumerate(ctrl)}
        t = sum(int(all(false(lit,u) for lit in source))<<k for k,source in enumerate(q))
        counts[t]+=1
        v = [report(x*size+y,raw) for y in range(size)]
        on = set()
        use = {}
        for j,i in enumerate(cols):
            hits = [k for k,c in enumerate(targets)
                    if (i in c or -i in c) and all(false(h,u) for h in c if abs(h)!=i)]
            assert bool(hits)==any(all(false(lit,u) for lit in src) for src in demand[i])
            assert all(bool(hits)==(v[y]!=v[y^(1<<j)]) for y in range(size))
            if hits:
                exposure[i]+=1
                on.add(j)
                k = hits[0]
                use[j] = (k,int((i in targets[k])!=word[i]))
        for a,s in allowed:
            if a!=t:
                continue
            seen.add((t,s))
            assert all(j in on for j in range(len(cols)) if s>>j&1)
            sign_word = [(-1)**sum(((mask>>k)&1)^adjust for j,(k,adjust) in use.items()
                                   if s>>j&1) for mask in v]
            assert sign_word==[term(s,y^w) for y in range(size)]
    assert seen == allowed
    assert len(set(exposure.values()))==1 and len(exposure)==len(cols)
    for t,num in counts.items():
        assert F(num,2**len(ctrl))==probability([(t>>i)&1 for i in range(len(q))],list(q.values()))
    # The uncomputed state has X amplitudes sign(s,w)*sqrt(p[s]).
    amps = [sum(term(s,y^w)*sqrt(p[s]) for s in range(size))/sqrt(size) for y in range(size)]
    assert abs(sum(a*a for a in amps)-1)<1e-12
    loss = indexed(tuple(range(1,n+1)),rows)
    good = [False]*size
    for y in range(size):
        assignment = word | {i:(y>>j)&1 for j,i in enumerate(cols)}
        good[y] = not report(sum(b<<(i-1) for i,b in assignment.items()),loss)
        assert good[y]==(y==w)
    expected = (1+3*sqrt(5))**2/64 if arcs is None else 1.
    assert abs(amps[w]**2-expected)<1e-12
    live = clock(np.array(amps),np.array(good),4)
    dead = clock(np.array(amps),np.array(good) & (word[1]!=sign),4)
    assert dead==0 and (not arcs or abs(live-1)<1e-11)
    print(n,len(rows),sign,len(allowed),F(min(exposure.values()),2**len(ctrl)),
          F(counts[0],2**len(ctrl)),round(expected,11),round(live,11),dead)
    if arcs and len(cols)==2:
        print('  survival',sorted(map(str,arcs.values())))


def check_cuts():
    # The demand graph and its complement may each have repeated neighborhoods.
    tested,accepted = 0,0
    for weights in product([HALF,THREE],repeat=3):
        q = dict(enumerate(weights))
        for ns in product(range(1,8),repeat=3):
            d = {j:{i for i in q if mask>>i&1} for j,mask in enumerate(ns)}
            good = all(prod(q[i] for i in set.union(*(d[j] for j in selected)))<=HALF**k
                       for k in (1,2,3) for selected in combinations(d,k))
            assert bool(transport(q,d))==good
            tested+=1
            accepted+=good
    print('all cuts',tested,accepted)


def ring(r):
    for i in range(r):
        left = [5*i+j for j in range(4)]
        yield left+[5*i+4]
        yield left+[5*((i+1)%r)+4]


def main():
    for sign in (0,1):
        for d in ([(2*i,2*i+1) for i in range(4)],
                  [(i,(i+1)%4) for i in range(4)],[(0,1)]*4):
            signed(print_case(d,False,sign),sign)
        signed(print_case(list(ring(1)),True,sign),sign)
        # Equal individual exposures and the same number of controls.
        # Only a proper target subset detects the missing capacity.
        for passed,incidence in enumerate(([list(range(5))]*3 + [list(range(5,10))],
                                            list(ring(2)))):
            trial = print_case(incidence,True,sign)
            costs,nb,answer = read(trial)
            assert set(costs.values())=={THREE} and len(costs)==10
            assert prod(costs.values()) < HALF**len(nb)
            assert set(map(len,nb.values()))=={5}
            assert bool(transport(costs,nb))==bool(passed)
            assert answer[1]==sign and unit_solution(trial,sign)==answer
            assert unit_solution(trial,sign^1) is None
            print('strict cut',len(answer),len(trial),sign,passed)
        r = 64
        rows = print_case(list(ring(r)),True,sign)
        q,d,w = read(rows)
        plan = transport(q,d)
        assert plan and len(q)==5*r and len(d)==2*r and len(q)<3*len(d)
        assert w[1]==sign and unit_solution(rows,sign)==w and unit_solution(rows,1-sign) is None
        used = Counter(a for a,b in plan if b!=-1)
        print('ring',len(w),len(rows),sign,len(d),len(q),len(plan),
              sum(k>1 for k in used.values()),max(p.denominator.bit_length() for p in plan.values()))
    check_cuts()


if __name__=='__main__':
    main()
