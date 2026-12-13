"""Every activated guard name on two 141-site prints, using the signed rows.

Use --heat for the two 16,057,964-spin predecoded replays. The repeated
bare and decorated clauses stay implicit. No generator maps reach the sampler.
"""

from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from sys import argv
from types import SimpleNamespace

import numpy as np

from check_numbered_branch_taps_on_the_switched_prism import (
    CheckBundles, actual_program, all_pivots_true, amplified, branch_slot,
    data, ok, switched)
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_registered_positive_heat_after_blue_fork_search import Tape, gap_one
from exact_pair_after_one_transposed_serial_prism_successor import (
    ActivatedSignals, MergedMarker, RestrictedCells, SignedGuard, SignedPaths)
from one_coalesced_cycle_at_the_original_serial_prism_tap import OneSix, transpose


def raw_bits(rows,n):
    """Exact Boolean columns in the order of a direct signed SAT split."""
    children = []
    counts = [1]
    children.append(())

    @cache
    def split(formula,free):
        if not free:
            assert not formula
            return 0
        assert len(children)<100000
        branches = []
        for b in (0,1):
            pin = {min(free):b}
            while True:
                pending = {}
                keep = []
                for row in formula:
                    if any(pin.get(abs(x))==int(x>0) for x in row):
                        continue
                    left = tuple(x for x in row if abs(x) not in pin)
                    if not left:
                        break
                    if len(left)==1:
                        x, = left
                        if pending.setdefault(abs(x),int(x>0))!=int(x>0):
                            break
                    else:
                        keep.append(left)
                else:
                    if pending:
                        pin.update(pending)
                        continue
                    y = split(tuple(sorted(set(keep))),free-frozenset(pin))
                    if counts[y]:
                        branches.append((pin,y))
                break
        children.append(branches)
        counts.append(sum(counts[y] for _,y in branches))
        return len(children)-1

    root = split(tuple(rows),frozenset(range(1,n+1)))
    w = counts[root]
    print("direct raw count, states",w,len(counts),flush=True)
    columns = [None]
    for j in range(1,n+1):
        col = []
        for node in children:
            u = 0
            for pin,y in node:
                tail = ((1<<counts[y])-1)*pin[j] if j in pin else col[y]
                u = (u<<counts[y])|tail
            col.append(u)
        columns.append(col[root])
    return w,columns


def signal_columns(g,w,columns):
    """Check all guard equations simultaneously on every accepted assignment."""
    allbits = (1<<w)-1
    local = ActivatedSignals(g)
    tables = {u:local.local(u) for u in g.names}
    assert [tables[u][0] for u in g.primary]==[(i,) for i in range(1,g.n+1)]

    @lru_cache(128)
    def output(u):
        result = seen = 0
        support,t = tables[u]
        for bits,z in t.items():
            mask = allbits
            for i,b in zip(support,bits,strict=True):
                mask &= columns[i] if b else ~columns[i]
            seen |= mask
            if z:
                result |= mask
        assert seen==allbits
        return result

    for row in g.rows:
        a,b,c = map(output,row)
        assert (a|b|c)==allbits and not (a&b or a&c or b&c)
    assert output(g.mark)==int(not g.inverted)*allbits
    print("all rows, support widths",len(g.rows),dict(Counter(len(s) for s,t in tables.values())),flush=True)
    return output


def stopping(m,count):
    """Every possible first replacement and the remaining unit outcome."""
    parts = [m.rule.constants+m.credit,*m.late_weights()]
    assert sum(parts)==count
    total = 1
    prob = Fraction(1)
    marked = Fraction(0)
    tape = []

    class Choices:
        def __init__(self,steps):
            self.steps = list(reversed(steps))

        def randrange(self,n):
            limit,k = self.steps.pop()
            assert limit==n and 0<=k<n
            return k

    for j,a in enumerate(parts):
        total += a
        if a:
            hit = Choices(tape+[(total,int(j==0))])
            assert m.floor_coin(hit)==1 and not hit.steps
        tape.append((total,a if j else 0))
        marked += prob*Fraction(a,total)
        prob *= Fraction(total-a,total)
    miss = Choices(tape)
    assert m.floor_coin(miss)==0 and not miss.steps
    assert prob==Fraction(1,1+count) and marked==1-prob


def comparison(program,pair,guard,bits,width,output,auto):
    """Check equality directly on the two selected service incidences."""
    rec = SimpleNamespace(edit=OneSix(transpose(program,*pair)))
    assert rec.edit.original==program
    old = rec.edit.record
    a,b = [guard.rows[x//3][(y-x)%3] for x,y,_ in (old.triples[i] for i in pair)]
    assert (a in guard.default)==(b in guard.default)
    mask = (1<<width)-1
    kept = mask^(output(a)^output(b))
    count = kept.bit_count()
    const = (kept & 1)+(kept>>(width-1))
    decision = count>const
    m = MergedMarker(rec,decision=decision)
    assert m.rule.constants==const
    residue = kept&~(1|(1<<(width-1)))
    weights = []
    for i,core in m.rule.groups():
        pin = m.rule.cells[i][3]
        group = mask
        for v,value in (*pin.items(),*core.items()):
            group &= bits[v] if value else ~bits[v]
        assert not group&~residue
        residue ^= group
        size = m.rule.mass(i,core)
        assert size>0 and size==group.bit_count()
        weights.append(size)
    assert not residue
    stopping(m,count)
    if auto:
        m = MergedMarker(rec)
        assert m.first is not None
        stopping(m,count)
    print("slots, c, count, patterns, live weights, credit",pair,const,count,
          len(m.patterns),weights,m.credit,flush=True)
    return m,count


def serial(positive,heat):
    g = switched(1,[(1,),(1 if positive else -1,)])
    width,bits = raw_bits(g.clauses,g.N)
    assert width==(1611074 if positive else 155522)
    # A zero-first split and the two known constant words place these at the ends.
    assert all(x&1 and not x>>(width-1) for x in bits[1:])
    for inv in (False,True):
        program = actual_program(g.N,g.clauses,inv)
        record = data(SimpleNamespace(program=program))
        guard = SignedGuard(record,allow_rail_first=True)
        assert guard.clauses==tuple(tuple(sorted(r,key=abs)) for r in g.clauses)
        output = signal_columns(guard,width,bits)
        print("repeated sign and inverted tap",positive,inv,flush=True)
        def test(s,t,automatic=False):
            return comparison(program,(s,t),guard,bits,width,output,automatic)
        z,y = [g.positions[j]+1 for j in g.routes.branches[1]]
        u = guard.primary[z-1]
        bar = guard.rows[0][0]
        slack, = {v for row in guard.rows if u in row and bar in row
                  for v in row if v not in (u,bar)}
        e = next(guard.edges[3*i,3*i+row.index(slack)]
                 for i,row in enumerate(guard.rows) if slack in row)
        marker = record.marker
        _,c0 = test(e,branch_slot(guard,1))
        m,c1 = test(marker,branch_slot(guard,y,inv))
        _,c2 = test(branch_slot(guard,2),branch_slot(guard,z))
        assert (c0,c1,c2)==((864576,717121,864578) if positive else (0,1,2))
        if positive:
            assert m.rule.acquire() is None
            try:
                MergedMarker(m.rec)
            except ValueError as err:
                assert "unknown viability" in str(err)
            else:
                raise AssertionError("missing decision")
            m,w = test(7263,12708,True)
            assert w==805538 and len(m.patterns)==26 and len(m.patterns[0])==6
            _,w = test(marker,branch_slot(guard,3,inv),True)
            assert w==402769
            m,w = test(marker,branch_slot(guard,83,inv),True)
            assert w==145153
            if heat:
                p = CheckBundles(m.rec.edit.program)
                all_one = {u for u in guard.names if output(u)&1}
                for flag,assignment in enumerate((guard.default,all_one)):
                    sel = guard.lift(assignment)
                    assert m.rec.edit.accepts(sel)
                    charged_hot(flag,sel,p,m,w)
                del p
        output.cache_clear()


class Hot(Tape):
    """An accepted seed after a failed heat proposal, charging the edited floor."""
    def __init__(self,p,m,bits,gap):
        super().__init__(p,m,bits)
        self.total = self.first = 1+m.rule.constants+m.credit
        self.retry = True
        self.extra = 27*(gap-1)*(2*p.N+31)

    def randrange(self,n):
        if self.retry:
            assert n in (28,730)
            return 0
        if not self.floor:
            self.floor = True
            assert n in (28,730)
            return 0
        assert not self.left
        if n==self.first:
            return 0
        assert n>self.total
        size = n-self.total
        self.total = n
        return size

    def getrandbits(self,k):
        if self.retry:
            self.retry = False
            assert k<=self.left
            return 1
        if self.delivered and self.extra:
            assert 0<k<=self.extra
            self.extra -= k
            return 0
        return super().getrandbits(k)


def charged_hot(marked,sel,p,m,count):
    """This logical seed is compatible after the transposition only."""
    assert p.verify(sel,marked)==(0,marked)
    bits = gap_one(p,sel,marked) | (1<<int(np.argmax(p.old)))
    before = m.rec.edit.original
    i,j = (before.successor.index(x) for x in m.rec.edit.pair)
    r,s = (2+p.V+3*(2*p.V//3+t) for t in (i,j))
    (x,y,a),(z,t,b) = [map(int,p.links[h]) for h in (r,s)]
    assert a==b and ((bits>>x)^(bits>>t))&1==a and ((bits>>z)^(bits>>y))&1==b
    new = bits ^ (1<<x) ^ (1<<y)
    assert ((new>>x)^(new>>t))&1!=a and ((new>>z)^(new>>y))&1!=b
    u,v,d = p.links.T
    spins = np.unpackbits(np.frombuffer(new.to_bytes((p.N+7)//8,"little"),
                          dtype=np.uint8),bitorder="little")[:p.N]
    assert np.array_equal(spins[u]^spins[v],d)
    assert spins[p.probe[0]]^p.probe[1]==marked
    gap = 0
    changed = set()
    for k in (x,y):
        edge = (k-len(p.old))//12
        assert edge not in changed
        changed.add(edge)
        price = local_prices(0,int(p.first[edge]),1-int(p.first[edge]))
        at = len(p.old)+12*edge
        assert price[(bits>>at)&4095]==-5
        gap += price[(new>>at)&4095]+5
    assert gap>0
    floor = -len(p.old)//2-5*len(p.first)
    spare = len(p.first)-3-3*p.V
    m.rec.unit = 3**(3+spare)<<p.V
    # A seed satisfying every parity check is unchanged by the uniform projection.
    m.rec.fiber = SimpleNamespace(logical_count=1<<(p.N-len(p.links)),probe=p.probe,
                                  uniform_logical=lambda rng:rng.getrandbits(p.N))
    m.rec.law = SimpleNamespace(floor=floor,N=p.N,energy={new:floor+gap}.__getitem__)
    tape = Hot(p,m,new,gap)
    assert m.draw_registered(tape)==(1,1^marked)
    assert tape.total==1+count and tape.delivered and not tape.extra
    print("post-edit hot seed, XOR, gap, charged count",marked,gap,tape.total,flush=True)


def growing():
    """For all-one and contradictory SAT inputs the easy assignment survives."""
    for k in (1,4,16,64):
        for sign in (1,-1):
            g,z = amplified(1,[(1,1,1),(sign,)*3],k)
            p = SignedPaths(g.clauses)
            site = p.pools[0][k+4*2+3]
            w = list(g.encode([1]*g.routes.n))
            assert w[site-1]==0
            w[site-1] = 1
            assert ok(w,g.clauses)
            # Activation compared to this primary is exactly this unit.
            test = RestrictedCells(p,({site:1},))
            assert test.constants==1
            first = test.acquire()
            assert first is not None
            assert test.mass(*first)>=test.advance
            print("length, sign, primary count, switched site, scans, advance, mass bits",
                  k,sign,g.N,site,test.search.scans,test.advance,
                  test.mass(*first).bit_length(),flush=True)


if __name__=="__main__":
    all_pivots_true()
    growing()
    for positive in (True,False):
        serial(positive,"--heat" in argv)
