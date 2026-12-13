"""Exercise the supplied-clause-free component constructor on the measured SAT image."""

from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from random import Random
from sys import argv
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import (
    BranchExtension, ComponentPair, balanced, components, excess, restrictions)
from check_both_physical_signs_of_the_guarded_prism_replacement import two_taps
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_signed_gate_recovery_for_qhorn_prism_markers import branch_measure
from check_the_guarded_split_twice_at_the_numbered_prism_marker import (
    data, bill, truth)
from linear_positive_triples_on_a_programmable_prism import linear_marker,Split,sorted_row
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series
from reaching_a_late_exhaustive_search_on_the_guarded_prism import LatePair
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from signed_gate_recovery_for_qhorn_prism_markers import QHornPair,read_floor_primaries


def score(n,f,rec,rng):
    expected = truth(n,f,0)
    a = ComponentPair(rec)
    g = a.g
    marked = list(a.selected())
    assert len(marked)==len(expected)
    support = set()
    for sel in [g.lift(g.default)]+marked:
        y = rec.lift(sel,rng)
        bit = int(rec.marker in sel)^rec.inverted
        if bit:
            v = read_floor_primaries(rec,g,y)
            support.add(sum(t<<i for i,t in enumerate(v)))
        else:
            try:
                read_floor_primaries(rec,g,y)
            except ValueError as err:
                assert "unmarked" in str(err)
            else:
                raise AssertionError("missed the unmarked assignment")
        first,second,toggle = rec.fiber.output
        assert (((y>>first)^(y>>second)^toggle)&1)==bit
    assert support==expected
    coin = a.short_coin()
    tail = Fraction(1,1<<2000)
    assert rec.law.q < Fraction(1,1<<(rec.law.N+2000))
    assert abs(coin.probability()-Fraction(len(expected),1+len(expected)))+tail<=coin.error<Fraction(1,4)
    print("tap sign, measured spins, probes, marked solutions, depth, draws",
          rec.inverted,rec.law.N,len(rec.fiber.logical)*30+14,len(marked),a.other.stats["depth"],
          [a.draw(rng) for _ in range(2)],flush=True)
    return marked[-1] if marked else g.lift(g.default)


def bundles(inv):
    f = ((1,2,3),(-1,-2,-3))
    job,reader,obs,tap = carrier(two_taps(3,f,0,inv)[0])
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.inverted==inv
    assert branch_measure(rec)[0]==2
    try:
        QHornPair(data(linear_marker(3,f,0,triads=True)))
    except ValueError as err:
        assert "outside q-Horn" in str(err)
    else:
        raise AssertionError("opposite clauses admitted a common chart")
    score(3,f,rec,Random(4461))


def physical(side):
    fs = (((-1,),),((1,),(-1,)),((1,-1),))
    programs = [two_taps(1,f,0,inv)[0] for inv in (False,True) for f in fs]
    assert {p.m for p in programs}=={63}
    rows,pins,series = emit_series(programs,side,103445)
    reader = PackedReader(rows)
    print("numbered rows, pins, 16 times cutoff",side,len(rows),len(pins),
          45*reader.n*(7*(2*reader.n+31)+6)//2,flush=True)
    rng = Random(18768)
    for g,f,(obs,tap) in zip(programs,fs+fs,series,strict=True):
        rec = ReceivedJoin(reader,pins,obs,tap)
        assert rec.inverted==g.inverted
        sel = score(1,f,rec,rng)
        print("tap, full costs before and after repair",tap,
              bill(reader,rec,obs,tap,pins,sel,rng),flush=True)


def grid(m,d,blocked,linked):
    # x controls the two families of directed contacts. y is local to a cell.
    clauses = []
    k = 2*d+6
    def y(i,j):
        return 2+k*(i*m+j)
    for i,j in product(range(m),repeat=2):
        v = y(i,j)
        for p,q in combinations(range(2*d),2):
            sign = 1 if p//d==q//d else -1
            clauses.append(tuple(sign*z for z in (v+1+p,v+1+q,v)))
        t,c,e,u,w = range(v+1+2*d,v+k)
        end = (i,j) in ((m-1,0),(0,m-1))
        lock = end or (blocked and i==j==0)
        for a,b in ((t,c),(-c,e),(-e,t),(-t,u),(-u,w),(-w,-t if lock else t)):
            clauses.append((a,b,-v if end else v))
        for vertical in (0,1):
            line,pos,gate = (j,i,-1) if vertical else (i,j,1)
            r = pos+1 if pos+1<m else pos-1
            later = y(r,j) if vertical else y(i,r)
            if pos+1<m:
                first,second = (v,later) if not line or not pos%2 else (later,v)
                clauses.append((-first,second,gate))
            if linked:
                names = range(v+1+d,v+1+2*d) if vertical else (*range(v+1,v+1+d),t,c,e,u,w)
                for site in names:
                    clauses.append((site,later,gate))
    return k*m*m+1,tuple(clauses)


def local(m,d,blocked,linked,vertical,line,pos,a,b):
    # a is this center. b is its one conditional neighbor, at the
    # successor along the path, or at the predecessor at the last position.
    end = (line,pos) in ((0,m-1),(m-1,0))
    if (end and a) or (blocked and not (line or pos or a)):
        return 0
    hook = 32 if a or end else 3
    if linked and not b:
        core = 1 if a else d+1
        if not vertical:
            hook = 1
    else:
        core = (2<<d)-1 if a else (d+1)**2
    return core*hook


def count(m,d,blocked,linked,vertical):
    value = 1
    for line in range(m):
        vec = [1,1]
        for pos in range(m-1):
            nxt = [0,0]
            for a,b in product((0,1),repeat=2):
                if (a<b if line and pos%2 else a>b):
                    continue
                amount = vec[a]*local(m,d,blocked,linked,vertical,line,pos,a,b)
                if pos==m-2:
                    amount*=local(m,d,blocked,linked,vertical,line,pos+1,b,a)
                nxt[b]+=amount
            vec = nxt
        value*=sum(vec)
    return value


def prices():
    # Independent truth checks within each cell and on the center graph.
    m,d = 2,3
    k = 2*d+6
    cases = positions = 0
    for blocked,linked in product((False,True),repeat=2):
        n,f = grid(m,d,blocked,linked)
        centers = tuple(range(2,n+1,k))
        for vertical in (0,1):
            weights = {}
            for i,v in enumerate(centers):
                l,p = divmod(i,m)
                line,pos = (p,l) if vertical else (l,p)
                u = centers[i^(2 if vertical else 1)]
                local_rows = [row for row in f if any(v<abs(x)<v+k for x in row)]
                for a,b in product((0,1),repeat=2):
                    freq = 0
                    for word in product((0,1),repeat=k-1):
                        q = dict(zip(range(v+1,v+k),word))|{1:vertical,v:a,u:b}
                        if all(any(q[abs(t)]==(t>0) for t in reversed(row)) for row in local_rows):
                            freq+=1
                        cases+=1
                    assert freq==local(m,d,blocked,linked,vertical,line,pos,a,b)
                    weights[v,a,u,b] = freq
            cross = [row for row in f if all(abs(t) in (1,*centers) for t in row)]
            total = 0
            for bits in product((0,1),repeat=m*m):
                z = dict(zip(centers,bits))|{1:vertical}
                pr = int(all(any(z[abs(t)]==(t>0) for t in row) for row in cross))
                for i,v in enumerate(centers):
                    u = centers[i^(2 if vertical else 1)]
                    pr*=weights[v,z[v],u,z[u]]
                total+=pr
                positions+=1
            assert total==count(m,d,blocked,linked,vertical)
    print("local truth words, center assignments",cases,positions,flush=True)


def forward(n,f,inv):
    # Preserve both real split stages but evaluate the invariant first default once.
    a = linear_marker(n,f,0)
    rows = list(a.layers[0].rows)
    if inv is not None:
        b = a.source.old.marker
        j = rows.index((a.source.complement[b],b,b+1))
        rows[0],rows[j] = rows[j],rows[0]
    first = Split(rows,bool(inv)).program
    d = first.default
    order = tuple(sorted_row(row,d,first.marker) for part in first.parts() for row in part)
    g = Split(order,bool(inv),by_color=True).program
    return data(SimpleNamespace(program=g))


def scramble(n,rows):
    rng = Random(11661+n)
    perm = list(range(1,n+1))
    rng.shuffle(perm)
    signed = [None]+[v*rng.choice((-1,1)) for v in perm]
    hidden = [tuple(signed[abs(t)]*(1 if t>0 else -1) for t in rng.sample(row,len(row)))
              for row in rng.sample(rows,len(rows))]
    return tuple(hidden),signed


def lift_check(d,signed,blocked,raw):
    for bit in (0,1):
        v = d.solve({abs(signed[1]):bit^(signed[1]<0)})
        assert (v is None)==blocked
        if v is None:
            continue
        original = tuple(v[abs(x)-1]^(x<0) for x in signed[1:])
        assert original[0]==bit
        assert all(any(original[abs(t)-1]==(t>0) for t in row) for row in raw)
        if hasattr(d.g,"lift"):
            sel = d.g.lift(d.g.complete(v))
            assert (d.g.marker in sel)^d.g.inverted


def grids():
    import networkx as nx
    for m,d,linked,inv in ((2,3,False,None),(3,3,False,None),(2,3,True,False),
                           (3,3,True,True),(4,4,True,None),(8,8,True,None)):
        sizes = set()
        for bad in (False,True):
            n,f = grid(m,d,bad,linked)
            assert len(set(frozenset(map(abs,c)) for c in f))==len(f)
            assert all(len(c)==len(set(map(abs,c)))==3 for c in f)
            assert {x for row in f for x in row}==set(range(1,n+1))|set(range(-n,0))
            if linked:
                # Each variable is adjacent to 1. The rest remain connected after any one deletion.
                g = nx.Graph(edge for c in f for edge in combinations(map(abs,c),2))
                assert g.degree(1)==n-1
                g.remove_node(1)
                assert nx.is_biconnected(g)
            hidden,signed = scramble(n,f)
            tags = 0
            old = None
            if m<=3:
                r = forward(n,hidden,inv)
                tags = len(r.triples)
                sizes.add(tags)
                pair = ComponentPair(r)
                chart = pair.other
                assert pair.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in hidden)
                old = branch_measure(r)
                assert old[0]>old[1]
            else:
                chart = BranchExtension(SimpleNamespace(n=n,clauses=hidden))
            assert len(chart.roots)==1 and chart.roots[0].split==abs(signed[1])
            assert [len(ch) for ch in chart.roots[0].children]==[m,m]
            assert chart.stats['depth']==1+m.bit_length()
            lift_check(chart,signed,bad,f)
            odds = tuple(count(m,d,bad,linked,v) for v in (0,1))
            assert all(bool(w)!=bad for w in odds)
            print("grid",m,d,linked,inv,bad,n,len(f),tags,old,
                  tuple(odds if m<=3 else (w.bit_length() for w in odds)),chart.stats,flush=True)
        assert len(sizes)<=1



def small():
    # Two cuts of the same labels, with conditionally incompatible clauses.
    rows = [(1,2,6),(1,10,14),(-1,2,10),(-1,6,14)]
    for i in range(4):
        tail = tuple(2+4*i+j for j in range(4))
        rows.extend((tail,tuple(-x for x in tail)))
    rec = forward(17,tuple(rows),None)
    sol = ComponentPair(rec)
    assert len(rec.triples)==2727
    assert sol.other.roots[0].split==1
    good = [v for v in range(1,18) if balanced(restrictions(rows,v),excess(rows))]
    assert good==[1]
    assert branch_measure(rec)==(19,12)
    try:
        LatePair(rec)
    except ValueError as why:
        assert "large free half" in str(why)
    else:
        raise AssertionError("unexpected free half")
    support = truth(17,rows,0)
    assert Counter(a%2 for a in support)=={0:21609,1:21609}
    print("seed",len(support),branch_measure(rec),sol.other.stats,flush=True)
    # A connected, satisfiable formula outside this acquisition rule.
    triples = tuple(tuple((3*l+j+1)*(-1 if sum(w)%3 else 1) for l,j in enumerate(w))
                    for w in product(range(3),repeat=3))
    trap = forward(9,triples,None)
    assert truth(9,triples,0)
    assert not any(balanced(restrictions(triples,v),27) for v in range(1,10))
    try:
        ComponentPair(trap)
    except ValueError as err:
        assert "no balanced variable" in str(err)
    else:
        raise AssertionError("unexpected acceptance")
    print("tripartite refusal",len(truth(9,triples,0)),flush=True)


def pin_check():
    rng = Random(7178)
    total = splits = leaves = pins = missed = 0
    for n in range(4,8):
        for _ in range(25):
            extra = tuple(tuple(u*rng.choice((-1,1)) for u in rng.sample(range(1,n+1),rng.randrange(1,n+1)))
                          for _ in range(rng.randrange(8)))
            rows = ((1,2,3),(-1,-2,-3))+extra
            try:
                tree = BranchExtension(SimpleNamespace(n=n,clauses=rows))
            except ValueError as err:
                assert "no balanced variable" in str(err)
                missed+=1
                continue
            total+=1
            splits+=tree.stats['splits']
            support = truth(n,rows,0)
            actual = [sum(y<<i for i,y in enumerate(v)) for v in tree.inputs()]
            assert set(actual)==support and len(actual)==len(support)
            leaves+=len(support)
            for _ in range(15):
                query = {i: rng.randrange(2) for i in range(1,n+1) if rng.randrange(2)}
                restricted = {a for a in support if all((a>>(i-1))&1==t for i,t in query.items())}
                w = tree.solve(query)
                pins+=1
                if w is None:
                    assert not restricted
                else:
                    assert sum(t<<i for i,t in enumerate(w)) in restricted
    print("accepted, declined, split nodes, leaves, pins",total,missed,splits,leaves,pins,flush=True)


def taps():
    count = layouts = 0
    for k in (1,2,3):
        rows = [tuple(c) for t in range(2) for c in product((-1,1),repeat=t)]
        rows+= [(-1,-1,-1),(1,1,-1)]
        if k==3:
            rows+= [(-1,-2,3),(1,2,-3),(1,2,3)]
        for f in ((),*[(c,) for c in rows],((-1,),(1,)),((-1,),(-1,))):
            expected = truth(k,f,0)
            for inv in (False,True,None):
                g = linear_marker(k,f,0,triads=True).program if inv is None else two_taps(k,f,0,inv)[0]
                r = data(SimpleNamespace(program=g))
                assert r==forward(k,f,inv)
                s = ComponentPair(r)
                assert s.g.rail_first==(inv is not None)
                assert set(s.other.inputs())=={tuple((a>>j)&1 for j in range(k)) for a in expected}
                assert all((r.marker in sel)^bool(inv) for sel in s.selected())
                assert len(list(s.selected()))==len(expected)
                layouts+=1
                count+=len(expected)
    print("tap comparisons",layouts,count,flush=True)


if __name__=="__main__":
    if len(argv)==1 or "--small" in argv:
        taps()
        small()
        pin_check()
    if len(argv)==1 or "--grid" in argv:
        prices()
        grids()
    for inv in (False,True):
        if len(argv)==1 or "--bundles" in argv:
            bundles(inv)
        if len(argv)==1 or "--physical" in argv:
            physical(inv)
