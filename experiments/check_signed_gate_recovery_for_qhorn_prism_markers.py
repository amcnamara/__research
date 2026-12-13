"""Replay the two-split inverse. Only verification receives the old circuit and lift maps."""

from collections import Counter
from fractions import Fraction
from itertools import islice,product,combinations
from random import Random
from sys import argv

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_the_guarded_split_twice_at_the_numbered_prism_marker import data,bill,truth,decode,projections
from linear_positive_triples_on_a_programmable_prism import linear_marker
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import GuardedPair
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from signed_gate_recovery_for_qhorn_prism_markers import QHornPair,SignedGuard,SignedExtension,chart,read_floor_primaries


def same(a,rec,support,*,verbose=False):
    solver = QHornPair(rec)
    g = solver.g
    marked = list(solver.selected())
    decoded = [decode(a,w)%(1<<g.n) for w in marked]
    assert set(decoded)==support and len(decoded)==len(support)
    assert decode(a,g.lift(g.default))==a.initial
    assert set(marked)==set(GuardedPair(rec).selected())
    assert not projections(g)[2]
    coin = solver.short_coin()
    # Cancel common lift factors and bound the heat by 2^N q.
    p = Fraction(len(support),1+len(support))
    assert rec.law.q < Fraction(1,1<<(rec.law.N+2000))
    assert abs(p-coin.probability())+Fraction(1,1<<2000)<=coin.error<Fraction(1,4)
    if verbose:
        print("signed chart",g.n,g.clauses,g.gates,g.primary,g.isolated,
              "weights",solver.other.weights,"marked",len(marked),flush=True)
    return solver,marked


def compare_primary(a,rec,d,sel,raw):
    if rec.marker in sel:
        result = read_floor_primaries(rec,d.g,raw)
        assert sum(x<<j for j,x in enumerate(result))==decode(a,sel)%(1<<d.g.n)
    else:
        try:
            read_floor_primaries(rec,d.g,raw)
        except ValueError as err:
            assert "unmarked" in str(err)
        else:
            raise AssertionError("lost the default")


def predecoded():
    for f in (((-1,-2,3),),((1,2,-3),),((-1,-2,-3),)):
        a = linear_marker(3,f,0,triads=True)
        job,reader,obs,tap = carrier(a.program)
        rec = ReceivedJoin(reader,{},obs,tap)
        d,marked = same(a,rec,truth(3,f,0),verbose=True)
        assert d.g.clauses==f
        rng = Random(4321)
        print("parsed bundles, pairs, tap, exact draws",rec.law.N,len(obs),tap,
              [d.draw(rng) for _ in range(3)],flush=True)
        for sel in [d.g.lift(d.g.default),*marked]:
            w = rec.lift(sel,rng)
            raw = w.to_bytes((rec.law.N*30+7)//8,"little")
            def bit(i):
                j,k = divmod(i-1,8)
                return (raw[j]>>k)&1
            assert all(bit(x)^bit(y)==z for (x,y),z in obs)
            assert bit(tap[0])^bit(tap[1])==int(rec.marker in sel)
            compare_primary(a,rec,d,sel,w)


def physical(side):
    # The larger implication cases use the predecoded bundle controls above.
    formulas = [((-1,-1,-1),),((1,),(-1,)),((1,1,-1),)]
    models = [linear_marker(1,f,0,triads=True) for f in formulas]
    assert {a.program.m for a in models}=={63}
    stream,pins,series = emit_series((a.program for a in models),side,830525)
    reader = PackedReader(stream)
    rng = Random(3111)
    print("actual rows, bundles, frame, cutoff times 16",side,len(stream),reader.n,len(pins),
          45*reader.n*(7*(2*reader.n+31)+6)//2,flush=True)
    for a,f,(obs,tap) in zip(models,formulas,series,strict=True):
        rec = ReceivedJoin(reader,pins,obs,tap)
        d,marked = same(a,rec,truth(1,f,0),verbose=True)
        print("physical probes",tap,len(obs),[d.draw(rng) for _ in range(3)],flush=True)
        sel = marked[-1] if marked else d.g.lift(d.g.default)
        compare_primary(a,rec,d,sel,rec.lift(sel,Random(5518)))
        print("named representative before and after repair",
              bill(reader,rec,obs,tap,pins,sel,rng),flush=True)


def syntactic(n,rows):
    return any(all(sum(w[abs(x)-1] if x>0 else 2-w[abs(x)-1] for x in row)<=2 for row in rows)
               for w in product(range(3),repeat=n))


def aliases():
    rng = Random(18119)
    met = Counter()
    examples = [(0,f,p) for f in ((),((),),((),())) for p in range(3)]
    examples.extend((4,f,0) for f in (
        ((1,-1,2),), ((1,),(-1,)), ((-2,-2,-3),),
        ((1,1,1),(-1,2,1)), ((1,2,3,3,4,1),),
        ((-1,2,3),(-2,3,4),(1,-4,3)), ((-1,-2,3),(2,3,-4)),
        tuple(product(*((i,-i) for i in range(1,4))))[:7],
        tuple(product(*((i,-i) for i in range(1,4))))))
    for _ in range(224):
        n = rng.randint(1,4)
        f = tuple(tuple(rng.choice((-1,1))*rng.randint(1,n) for k in range(rng.randint(1,6)))
                  for j in range(rng.randint(0,6)))
        examples.append((n,f,rng.randrange(2)))
    for k,(n,f,pad) in enumerate(examples):
        a = linear_marker(n,f,pad,triads=True)
        if k%19==0:
            a = linear_marker(n,f,pad,triads=True,pad_to=len(a.layers[0].rows)+3)
        r = data(a)
        g = SignedGuard(r)
        assert g.n==n+pad
        sols = truth(n,f,pad)
        assert truth(g.n,g.clauses,0)==sols
        vec = set()
        for s in sols:
            bits = tuple((s>>j)&1 for j in range(g.n))
            vec.add(bits)
            sel = g.lift(g.complete(bits))
            assert decode(a,sel)%(1<<g.n)==s
        met["formulas"]+=1
        met["marks"]+=len(sols)
        met["unused"]+=len(g.isolated)
        exact = syntactic(g.n,g.clauses)
        try:
            ext = SignedExtension(g)
        except ValueError as error:
            assert not exact and "outside q-Horn" in str(error)
            met["noncharts"]+=1
            continue
        assert exact and set(ext.inputs())==vec
        for width in range(g.n+1):
            for bits in product((0,1),repeat=width):
                ans = ext.extension(bits)
                assert (ans is not None)==any(v[:width]==bits for v in vec)
                if ans is not None:
                    assert ans[:width]==bits and ans in vec
                met["prefixes"]+=1
        met["charts"]+=1
    # The signed CNF is not a transcript of user syntax or a padding boundary.
    simp = [data(linear_marker(n,f,p,triads=True)) for n,f,p in
            ((3,(),0),(1,(),2),(3,((1,-1),),0),(3,((1,-1,2),),0))]
    assert all(u==simp[0] for u in simp)
    assert SignedGuard(simp[0]).isolated==(1,2,3)
    print("truth and chart checks",sorted(met.items()),flush=True)


def no_chart(g):
    # Skip pinned names, replace each private row by its exact NAND.
    # On surviving triples include both the covering row and all exclusions.
    _,rows = g.propagate(1)
    occ = Counter(x for row in rows for x in row)
    cnf = []
    for row in rows:
        private = next((x for x in row if occ[x]==1),None)
        if private is not None and len(row)==3:
            cnf.append(tuple(-x for x in row if x!=private))
            continue
        cnf.append(row)
        cnf.extend((-x,-y) for x,y in combinations(row,2))
    try:
        chart(len(g.names),cnf)
    except ValueError as err:
        assert "outside q-Horn" in str(err)
    else:
        raise AssertionError("an unprojected exact-one relation acquired a chart")


def branch_measure(r):
    prev = GuardedPair(r,limit=len(r.triples))
    cost = len(prev.other.branch)
    cap = len(r.triples).bit_length()
    if cost>cap:
        try:
            GuardedPair(r)
        except ValueError as err:
            assert "budget" in str(err)
        else:
            raise AssertionError("pin count changed")
    return cost,cap


def mixed():
    for n in (4,14,31):
        a,b = n+1,n+2
        ring = tuple((-(i+1),-((i+1)%n+1),(i+2)%n+1) for i in range(n))
        # Two consecutive true inputs force the whole next cycle.
        easy = linear_marker(n,ring+((1,),(2,)),0,triads=True)
        assert branch_measure(data(easy))[0]==0
        signed = []
        for bad in (False,True):
            end = ((a,b),(a,-b),(-a,b),(-a,-b) if bad else (-a,b),(-1,a))
            f = ring+end
            obj = linear_marker(n+2,f,0,triads=True)
            r = data(obj)
            signed.append(obj.program)
            d = QHornPair(r)
            assert d.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in f)
            cost,cap = branch_measure(r)
            assert cost==n
            no_chart(d.g)
            assert not projections(d.g)[2]
            first = list(islice(d.other.inputs(),2))
            assert len(first)==(0 if bad else 2)
            if not bad:
                assert all(v[-2:]==(1,1) for v in first)
                assert d.other.extension((1,1))==(1,)*(n+2)
            u,v = 2,1
            for _ in range(n):
                u,v = v,u+v
            count = 0 if bad else u+1
            if n<=14:
                assert count==len(truth(n+2,f,0))
            print("mixed cycle",n,bad,len(d.g.rows),cost,cap,
                  Counter(d.other.weights.values()),count,flush=True)
        assert signed[0].m==signed[1].m and signed[0].default==signed[1].default
        assert signed[0].successor!=signed[1].successor


def graph_clauses(n,edges,s,t):
    clone_edges = [(i*s+a+1,j*s+b+1) for i,j in edges for a,b in product(range(s),repeat=2)]
    rows = tuple((-x,-y,-(s*n+t*k+r+1)) for k,(x,y) in enumerate(clone_edges) for r in range(t))
    return clone_edges,rows


def compiled(n,rows):
    """Use the exact final Split with its constant default evaluated once."""
    from linear_positive_triples_on_a_programmable_prism import Split,sorted_row
    from types import SimpleNamespace
    g = linear_marker(n,rows,0).program
    default = g.default
    stream = [sorted_row(row,default,g.marker) for part in g.parts() for row in part]
    return data(SimpleNamespace(program=Split(stream,False,by_color=True).program))


def graph_check():
    from math import comb,prod
    import networkx as nx
    total = trials = checks = 0
    for n in range(2,5):
        data_edges = tuple(combinations(range(n),2))
        s = n+6
        for tag in range(1,1<<len(data_edges)):
            edges = [p for j,p in enumerate(data_edges) if tag>>j&1]
            graph = nx.Graph()
            graph.add_nodes_from(range(n))
            graph.add_edges_from(edges)
            if not nx.is_connected(graph):
                continue
            total+=1
            m = len(edges)*s*s
            t = 6+(m-1).bit_length()
            alpha = max(sum(bits) for bits in product((0,1),repeat=n)
                        if all(not (bits[i] and bits[j]) for i,j in edges))
            # Integer masses at each possible occupancy vector of the clone groups.
            w = cnt = bad = small = 0
            for at in product(range(s+1),repeat=n):
                conflicts = sum(at[i]*at[j] for i,j in edges)
                choices = prod(comb(s,c) for c in at)
                weight = choices<<(t*(m-conflicts))
                w+=weight
                cnt+=choices
                bad+=weight*bool(conflicts)
                small+=weight*(not conflicts and sum(bool(x) for x in at)<alpha)
                trials+=1
            assert cnt==1<<(s*n)
            assert bad*64<=w and small*32<w-bad and 1+w>64
            assert Fraction(w-bad-small,w+1)-Fraction(1,64)-Fraction(1,4)>Fraction(43,64)
    for n,edges,s,t in ((2,[(0,1)],2,2),(3,[(0,1),(1,2)],1,2),
                         (2,[(0,1)],8,12)):
        clone,rows = graph_clauses(n,edges,s,t)
        assert len(set(frozenset(r) for r in rows))==len(rows)
        freq = Counter()
        mass = Counter()
        for state in range(1<<(n*s)):
            violations = [(a,b) for a,b in clone if (state>>(a-1))&(state>>(b-1))&1]
            freq[state] = 1<<(t*(len(clone)-len(violations)))
            for a,b in violations:
                assert freq[state^(1<<(a-1))]>=freq[state]<<t
                mass[a,b]+=freq[state]
                checks+=1
        assert all((v<<t)<=sum(freq.values()) for v in mass.values())
        if s<8:
            solutions = truth(n*s+len(rows),rows,0)
            assert Counter(k% (1<<(n*s)) for k in solutions)==freq
            a = linear_marker(n*s+len(rows),rows,0,triads=True)
            assert compiled(n*s+len(rows),rows)==data(a)
            d = QHornPair(data(a))
            assert d.g.clauses==rows
            selected = d.other.inputs()
            assert {sum(x<<i for i,x in enumerate(v)) for v in selected}==solutions
            print("small graph",n,s,t,len(solutions),len(d.g.rows),flush=True)
    print("connected graphs, occupancy vectors, single-edge charges",total,trials,checks,flush=True)


def graph_large():
    clone,rows = graph_clauses(2,[(0,1)],8,12)
    r = compiled(16+len(rows),rows)
    d = QHornPair(r)
    assert d.g.clauses==rows
    assert d.other.extension((1,)*784) is None
    x = d.other.extension((1,)*16)
    assert x==(1,)*16+(0,)*768
    word = d.g.lift(d.g.complete(x))
    assert d.g.marker in word
    print("full parameters at K2, endpoints, clauses, first rows, labels, selected",
          16,len(rows),len(d.g.rows),len(r.triples),len(word),flush=True)

    ring = tuple((v,(v+1)%31) for v in range(31))
    _,cycle = graph_clauses(31,ring,1,1)
    obj = linear_marker(62,cycle,0,triads=True)
    r = data(obj)
    d = QHornPair(r)
    cost,cap = branch_measure(r)
    assert cost==31>cap
    assert next(d.other.inputs())==(0,)*62
    no_chart(d.g)
    print("negative ternary cycle with private sites",len(d.g.rows),cost,cap,flush=True)



if __name__=="__main__":
    if len(argv)==1 or "--logical" in argv:
        mixed()
        aliases()
    if len(argv)==1 or "--graphs" in argv:
        graph_check()
        graph_large()
    if len(argv)==1 or "--bundles" in argv:
        predecoded()
    if len(argv)==1 or "--physical" in argv:
        for side in (False,True):
            physical(side)
