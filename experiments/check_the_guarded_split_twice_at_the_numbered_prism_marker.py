"""Actual double Split, original marker classes and the first-replacement coin."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations,product
from random import Random
from sys import argv
from types import SimpleNamespace

import networkx as nx

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_three_positive_uses_at_two_unobserved_sat_names import folded
from linear_positive_triples_on_a_programmable_prism import LinearMarker,linear_marker
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series,repair
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from shared_color_completions_at_the_prism_marker import SharedColorTable
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import Delay,GuardedPair,exact_pair,replaced,propagate


def data(a):
    """The projections of the exact numbered successor. No inner rows supplied."""
    g = a.program
    k = g.m
    assert g.advances(3)
    triples = tuple((i//3,(j-k)//3,(g.successor[j]-2*k)//3)
                    for i,j in enumerate(g.successor[:k]))
    return SimpleNamespace(triples=triples,marker=int(not g.inverted),inverted=g.inverted)


def truth(n,cnf,pad):
    return {i for i in range(1<<(n+pad))
            if all(any(((i>>(abs(x)-1))&1)^(x<0) for x in row) for row in cnf)}


def decode(a,sel):
    """Both of the compiler's public name maps are supplied only for checking."""
    last = a.layers[-1]
    raw = sum(1<<(last.rows[e//3][e%3]-1) for e in sel)
    full = last.lift(raw)
    old = a.decode(full)
    assert a.lift(old)==full
    return old


def verify(a,received,expected=None):
    d = GuardedPair(received)
    g = d.g
    assert g.inner==a.layers[0].program
    assert decode(a,g.lift(g.default))==a.initial
    out = set()
    for sel in d.selected():
        assert (g.marker in sel)!=bool(g.inverted)
        assert len(sel)*3==len(g.triples)
        assert all(len({g.triples[j][k] for j in sel})==len(sel) for k in range(3))
        old = decode(a,sel)
        prefix = old if g.inverted else old%(1<<(a.source.old.marker-1))
        assert prefix not in out
        out.add(prefix)
    if expected is not None:
        assert out==expected
    return d,out


def small(n,cnf,pad,*,pad_to=None):
    a = linear_marker(n,cnf,pad,triads=True,pad_to=pad_to)
    d,out = verify(a,data(a),truth(n,cnf,pad))
    excess = sum(max(len(c)-2,0) for c in cnf)
    assert d.other.cost<=excess
    return len(out),len(d.other.branch)


def old_guards():
    n = marked = 0
    letters = (-2,-1,1,2)
    rows = [r for k in range(3) for r in product(letters,repeat=k)]
    for m in range(3):
        for cnf in product(rows,repeat=m):
            for p in (0,1):
                c,b = small(2,cnf,p)
                assert b==0
                n+=1
                marked+=c
    rng = Random(31721)
    hist = Counter()
    for j in range(360):
        cnf = tuple(tuple(rng.choice((-3,-2,-1,1,2,3)) for _ in range(rng.randint(1,5)))
                    for i in range(rng.randint(1,4)))
        c,b = small(3,cnf,j%2)
        hist[b]+=1
        n+=1
        marked+=c
    # Pad by copies of an already present equation.
    for q in (15,19,90):
        c,b = small(2,((1,2),),0,pad_to=q)
        assert c==3 and b==0
    print("guarded instances, old words, mixed width branch census",n,marked,sorted(hist.items()),flush=True)


def general():
    # Exercise repeated names and constraints with one pinned parent of a slack.
    rng = Random(6125)
    total = models = 0
    for n in range(1,9):
        names = set(range(1,n+1))
        for case in range(200):
            rows = [tuple(rng.randint(1,n) for j in range(3)) for i in range(rng.randint(0,n+3))]
            pins = {j:rng.randint(0,1) for j in names if rng.randrange(6)==0}
            actual = list(Delay(names,propagate(rows,pins),n).words())
            exact = [{x for x in names if (i>>(x-1))&1} for i in range(1<<n)
                     if all(((i>>(x-1))&1)==b for x,b in pins.items())
                     and all(sum((i>>(x-1))&1 for x in row)==1 for row in rows)]
            assert len(actual)==len(exact) and set(map(frozenset,actual))==set(map(frozenset,exact))
            total+=1
            models+=len(actual)
    print("general residuals, completions",total,models,flush=True)


def projections(g):
    m = len(g.cycles)
    k = len(g.rows)
    reciprocal = all(len(c)==2 for c in g.cycles)
    blocks = all(len({v//3 for v in g.inner.successor[3*i:3*i+3]})==1 for i in range(k))
    passes = []
    for i,j,h in permutations(range(3)):
        tr = tuple((r[i],r[j],r[h]) for r in g.triples)
        graph = nx.Graph(((0,x),(1,y)) for x,y,z in tr)
        comp = list(nx.connected_components(graph))
        cells = {i,j}=={0,1} or ({i,j}=={0,2} and blocks)
        assert all(len(c)==6 for c in comp)==cells
        if {i,j}=={1,2}:
            assert min(map(len,comp))>=12
        try:
            RotationFactors(tr,g.marker)
        except ValueError:
            pass
        else:
            raise AssertionError("private color admitted")
        try:
            solver = RotationCover(tr,g.marker)
        except ValueError as exc:
            if cells and reciprocal:
                assert "nonbipartite" in str(exc)
            elif cells:
                assert "reciprocal" in str(exc)
        else:
            assert cells and reciprocal and not solver.branch
            passes.append((i,j,h))
    return m,blocks,passes


def bill(reader,rec,pairs,tap,pins,sel,rng):
    word = rec.lift(sel,rng)
    n = reader.n
    repeat = 2*n+31
    out = []
    for raw in (word,repair(reader,rec,word)):
        cost,u = reader.native.complete(raw)
        assert all(u[x]==b for x,b in pins.items())
        assert all(u[x]^u[y]==b for (x,y),b in pairs)
        z = int(u[tap[0]]^u[tap[1]])
        assert z==int(rec.marker in sel)^rec.inverted
        actual,registered = reader.native.prices(u,repeat)
        assert actual==cost
        out.append((tuple(map(int,u[list(tap)])),actual,registered))
    assert out[0][0]==out[1][0]
    assert 16*out[1][-1]<45*n*(7*repeat+6)//2
    return out


def physical(decorated):
    formulas = [((-1,),),((1,),(-1,)),((1,-1),)]
    models = [linear_marker(1,f,0,triads=True) for f in formulas]
    assert {a.program.m for a in models}=={63}
    rows,pins,series = emit_series((a.program for a in models),decorated,124810)
    reader = PackedReader(rows)
    rng = Random(9054)
    n = reader.n
    print("layout, rows, frame, size, threshold numerator over 16",decorated,len(rows),
          len(pins),n,45*n*(7*(2*n+31)+6)//2,flush=True)
    for a,f,(obs,tap) in zip(models,formulas,series,strict=True):
        rec = ReceivedJoin(reader,pins,obs,tap)
        d,seen = verify(a,rec,truth(1,f,0))
        assert not projections(d.g)[2]
        assert rec.program==a.program and rec.inverted==0
        coin = d.short_coin()
        counts = (1,len(seen))
        lo,hi = rec.interval(counts)
        assert (max(abs(b-coin.probability()) for b in (lo,hi))<=coin.error<F(1,4))
        assert hi-lo<F(1,1<<2000)
        sample = [d.draw(rng) for j in range(4)]
        assert all(set(x)<={0,1} for x in sample)
        print("CNF, links, tap, counts, short coin, exact draws",f,len(obs),tap,
              counts,coin.probability(),sample,flush=True)
        for sel in [d.g.lift(d.g.default),*d.selected()]:
            print("lift and repair",bill(reader,rec,obs,tap,pins,sel,rng),flush=True)


def growing():
    # The zero and complement rails are far from the only long names.
    for n in (4,9,16,31):
        yes = tuple((-(j+1),(j+1)%n+1) for j in range(n))
        no = yes+((1,2),(-1,-2))
        for bad,cnf in enumerate((yes,no)):
            a = linear_marker(n,cnf,0,triads=True)
            d,seen = verify(a,data(a),set() if bad else {0,(1<<n)-1})
            assert d.other.cost==0
            _,blocks,passes = projections(d.g)
            long = sum(len(c)>2 for c in d.g.cycles)
            assert not blocks and not passes and long>=n
            print("binary cycle, contradiction, first rows, long cycles, marked",n,bad,
                  len(d.g.rows),long,len(seen),flush=True)
        # One independent nonprivate ternary residual per distinct middle site.
        tri = tuple((j+1,(j+1)%n+1,(j+2)%n+1) for j in range(n))
        a = linear_marker(n,tri,0,triads=True)
        d = GuardedPair(data(a),limit=n)
        print("connected positive ternaries, branch sites, default cap",n,d.other.cost,
              len(d.other.branch),len(d.g.triples).bit_length(),flush=True)
        assert d.other.cost==len(d.other.branch)==n
        try:
            GuardedPair(data(a))
        except ValueError as exc:
            assert "budget" in str(exc) and n>len(d.g.triples).bit_length()
        else:
            assert n<=len(d.g.triples).bit_length()

    for n in (4,12,30):
        a = linear_marker(n,(),0,triads=True)
        d = GuardedPair(data(a))
        assert d.other.cost==0
        it = d.selected()
        first = [next(it) for j in range(8)]
        assert len(set(first))==8
        print("free-bit prefix",n,len(d.g.rows),len(first),flush=True)


def controls():
    for j,a in enumerate([LinearMarker(folded(i),folded=True,triads=True) for i in (0,1)] +
                         [linear_marker(1,((1,1,-1),),0,triads=True),
                          linear_marker(1,((1,),(-1,)),1,triads=True),
                          linear_marker(2,((1,2),),0,triads=True)]):
        _,reader,obs,tap = carrier(a.program)
        rec = ReceivedJoin(reader,{},obs,tap)
        d,out = verify(a,rec)
        assert len(out)==(2,0,2,0,3)[j]
        assert rec.triples==data(a).triples
        _,blocks,passed = projections(d.g)
        assert len(passed)==(4 if j==0 else 0)
        counts = (len(out),1) if rec.inverted else (1,len(out))
        if j<2:
            assert SharedColorTable(rec.triples,rec.marker).counts()==counts
        coin = d.short_coin()
        assert max(abs(b-coin.probability()) for b in rec.interval(counts))<=coin.error<F(1,4)
        print("preparsed",j,rec.law.N,len(obs),counts,rec.inverted,blocks,passed,flush=True)


def trials():
    class Script:
        def __init__(self,*tape):
            self.tape = iter(tape)

        def randrange(self,bound):
            b,x = next(self.tape)
            assert b==bound and 0<=x<b
            return x

        def getrandbits(self,n):
            return self.randrange(1<<n)

        def end(self):
            assert next(self.tape,None) is None

    survival = F(1)
    visits = F(0)
    for j in range(257):
        tape = [(i,1) for i in range(2,j+2)]
        rng = Script(*tape)
        assert replaced(range(j),rng)==0
        rng.end()
        rng = Script(*tape,(j+2,0))
        assert replaced(range(1<<50),rng)==1
        rng.end()
        assert survival==F(1,1+j) and visits<=1+j.bit_length()
        visits+=survival
        survival*=F(j+1,j+2)

    # All calls through acceptance of the first trial. Detect restarts at
    # the next arm choice. One default, one marked word, two thermal words.
    class Restart(Exception):
        pass

    class Branch(Exception):
        pass

    class Explorer(Script):
        def randrange(self,bound):
            try:
                b,x = next(self.tape)
            except StopIteration:
                if bound==5 and self.used:
                    raise Restart
                raise Branch(bound)
            self.used = True
            assert b==bound and 0<=x<b
            return x

        used = False

    q = F(1,16)
    law = SimpleNamespace(q=q,floor=0,energy=(0,0,1,2).__getitem__)
    for sign in (0,1):
        fiber = SimpleNamespace(logical_count=4,probe=(0,sign),
                                uniform_logical=lambda rng:rng.randrange(4))
        rec = SimpleNamespace(law=law,unit=1,fiber=fiber)
        masses = Counter()
        stack = [((),F(1))]
        leaves = 0
        while stack:
            tape,p = stack.pop()
            rng = Explorer(*tape)
            try:
                pair = exact_pair(lambda rr:replaced(range(1),rr),rec,rng)
                rng.end()
                masses[pair]+=p
            except Restart:
                masses[None]+=p
            except Branch as e:
                b, = e.args
                stack.extend((tape+((b,x),),p/b) for x in range(b))
                continue
            leaves+=1
        assert sum(masses.values())==1 and 0<masses[None]<F(1,2)
        z = sum(q**law.energy(w) for w in range(4))
        for a,b in product(range(2),repeat=2):
            mass = sum(q**law.energy(w) for w in range(4) if ((w&1)^sign)==(a^b))
            assert masses[a,b]/(1-masses[None])==mass/(2*z)
        print("exact first trial including all retries",sign,leaves,sorted(
            ((str(a),str(v)) for a,v in masses.items())),flush=True)


def clique():
    # The two cases have identical padded size and differ on three input clauses.
    from three_shore_sat_matching_by_independent_color_parities import parity_basis,ranked_matching
    for n in (4,6,9):
        base = tuple((i,j) for j in range(2,n+1) for i in range(1,j))
        wrong = ((-1,-2),(-1,-3),(-2,-3))
        models = [linear_marker(n,base+w,0,triads=True) for w in (base[:3],wrong)]
        sz = max(len(a.layers[0].rows) for a in models)
        for no,cnf in enumerate((base+base[:3],base+wrong)):
            a = linear_marker(n,cnf,0,triads=True,pad_to=sz)
            d,seen = verify(a,data(a),truth(n,cnf,0))
            assert len(seen)==(0 if no else n+1)
            assert d.other.cost==0
            g = d.g
            k = len(g.rows)
            t = g.triples
            pred = nx.Graph()
            pred.add_nodes_from(range(k))
            for j in range(k):
                u,v,w = [t[g.edges[3*j,3*j+r]][2]//3 for r in range(3)]
                pred.add_edges_from([(u,v),(u,w)])
            deps = nx.number_connected_components(pred)
            ranks = []
            for i,j in ((0,1),(0,2),(1,2)):
                comps = nx.number_connected_components(nx.Graph((e[i],~e[j]) for e in t))
                colors,ok = parity_basis(t,set(range(len(t))),i,j)
                ranks.append(len(colors))
                assert ok and len(colors)==2*k+comps-deps>=k+1
            old = ranked_matching(k*3,t)
            assert old.status=="rank cap" and old.rank==min(ranks)
            for j in range(k):
                profiles = set()
                for perm in permutations(range(3)):
                    cc = [t[g.edges[3*j+r,3*j+perm[r]]][2] for r in range(3)]
                    bits = frozenset(x for x in cc if cc.count(x)%2)
                    profiles.add(bits)
                assert sorted(map(len,profiles))==[1,1,1,3,3,3]
            print("all positive pairs plus three rows",n,no,k,deps,ranks,
                  "rank cap",2*(3*k).bit_length(),"marked",len(seen),flush=True)


def rare_path():
    # Include guards with no variable before the padding bits.
    for pad in (0,1,2):
        for cls in ((),((),),((),())):
            a = linear_marker(0,cls,pad,triads=True)
            d,seen = verify(a,data(a),truth(0,cls,pad))
            assert not projections(d.g)[2]
            print("zero input",pad,len(cls),len(seen))

    # Force proposals in the true higher-energy arm. The instrumented
    # tape exercises a positive-probability path, not an unbiased draw.
    models = [LinearMarker(folded(j),folded=True,triads=True) for j in (0,1)]
    models.append(linear_marker(1,((1,),(-1,)),0,triads=True))
    for a in models:
        _,reader,obs,tap = carrier(a.program)
        rec = ReceivedJoin(reader,{},obs,tap)
        rng = Random(1122)
        d = GuardedPair(rec)
        x = rec.shore.lift((rec.labels[i] for i in d.g.lift(d.g.default)),rng)
        assert rec.law.energy(x)==rec.law.floor
        fiber = rec.fiber
        for toggle in (1,0):
            w = x^(toggle<<fiber.probe[0])
            for j in sorted(fiber.singles):
                if rec.law.energy(w)>rec.law.floor:
                    break
                w ^= 1<<j
            gap = rec.law.energy(w)-rec.law.floor
            assert 0<gap<10
            assert fiber.uniform_logical(SimpleNamespace(getrandbits=lambda n:w))==w
            raw = fiber.lift(w,rng)
            out = tuple((raw>>(i-1))&1 for i in tap)
            assert out[0]^out[1]==toggle

            class Tape:
                step = False

                def randrange(self,n):
                    # Last arm, retain default, then accept at positive gap.
                    return 0 if self.step else n-1

                def getrandbits(self,n):
                    if n==1:
                        return out[0]
                    assert not self.step and n==fiber.n
                    self.step = True
                    return w

            tape = Tape()
            assert d.draw(tape)==out and tape.step
            print("real positive gap",a.program.inverted,rec.law.N,toggle,gap,out)


if __name__=="__main__":
    if len(argv)==1 or "--edge-cases" in argv:
        rare_path()
    if len(argv)==1 or "--fast" in argv:
        trials()
        general()
        controls()
        growing()
        clique()
    if len(argv)==1 or "--guards" in argv:
        old_guards()
    if len(argv)==1 or "--physical" in argv:
        for side in (False,True):
            physical(side)
