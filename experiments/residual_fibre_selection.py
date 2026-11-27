"""Discover binary Boolean polymorphisms, canonical fibres, and exact residual words."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from random import Random

from dense_affine_conditioning import full
from three_hole_augmentations import two_sat


def bits(m):
    while m:
        e = m & -m
        yield e
        m ^= e


def subsets(m):
    v = m
    while True:
        yield v
        if not v:
            return
        v = (v-1) & m


@dataclass(frozen=True)
class Table:
    scope: int
    rows: frozenset

    def project(self, keep):
        return Table(self.scope & keep, frozenset(x & keep for x in self.rows))

    def pin(self, fixed, value):
        use = self.scope & fixed
        return Table(self.scope ^ use, frozenset(x & ~use for x in self.rows if not ((x ^ value) & use)))


def table(sites, pred):
    scope = sum(1 << i for i in sites)
    return Table(scope, frozenset(x for x in subsets(scope) if pred(*(x >> i & 1 for i in sites))))


def f(x, y, zero, one):
    return x ^ ((x ^ y) & ((~y & zero) | (y & one)))


def possible_flags(r, n):
    return [z | o << n for z in subsets(r.scope) for o in subsets(r.scope)
            if all(f(x,y,z,o) in r.rows for x in r.rows for y in r.rows)]


def greatest_flags(n, active, prepared, on, off):
    flags = (active | active << n) & ~off
    while not on & ~flags:
        start = flags
        for local, valid in prepared:
            union = 0
            for pattern in valid:
                if not pattern & ~flags:
                    union |= pattern
            flags &= ~local | union
        if start == flags:
            return flags
    return None


def operation(n, active, tables):
    opts = [(r.scope | r.scope << n, possible_flags(r,n)) for r in tables]
    targets = [(i, i << n) for i in bits(active)] + [(i << n, i) for i in bits(active)]
    targets += [(i | i << n, j | j << n) for i,j in combinations(bits(active),2)]
    # Either ordering of two projection sites suffices: reversing the argument
    # order of a projection split swaps its two types and preserves the tables.
    for on, off in targets:
        op = greatest_flags(n,active,opts,on,off)
        if op is not None:
            zero, one = op & active, (op >> n) & active
            return zero ^ one, one & ~zero, active & ~(one | zero), one & zero
    return None


def selector_word(tables, selectors, ors, dominate=False):
    meet_constraints = []
    for r in tables:
        local = r.scope & selectors
        fibres = {}
        for row in r.rows:
            fibres.setdefault(row & local,set()).add(row & ~local)
        required = set().union(*fibres.values())
        candidates = [s ^ (local & ors) for s,fibre in fibres.items() if not dominate or fibre == required]
        meet_constraints.append((local, candidates))
    current = 0
    while True:
        start = current
        for local, patterns in meet_constraints:
            choices = [p for p in patterns if not (current & local & ~p)]
            if not choices:
                return None
            least = local
            for p in choices:
                least &= p
            assert least in choices
            current |= least
        if start == current:
            return current ^ ors


def affine_rows(r):
    a = next(iter(r.rows))
    forms = [(v,(a & v).bit_count() % 2) for v in subsets(r.scope) if v
             and all(((x ^ a) & v).bit_count() % 2 == 0 for x in r.rows)]
    if any(all((x & v).bit_count()%2 == b for v,b in forms) for x in set(subsets(r.scope))-r.rows):
        return None
    return forms


def binary_rows(r):
    holes = []
    for s in subsets(r.scope):
        if 1 <= s.bit_count() <= 2:
            image = {x & s for x in r.rows}
            holes += [(s,v) for v in subsets(s) if v not in image]
    if any(not any(x & s == v for s,v in holes) for x in set(subsets(r.scope))-r.rows):
        return None
    clauses = []
    for s,v in holes:
        lits = [(-i.bit_length() if i & v else i.bit_length()) for i in bits(s)]
        clauses.append((lits[0],lits[-1]))
    return clauses


STUCK = object()


def solve(n, active, tables, stats):
    if any(not r.rows for r in tables):
        return None
    tables = [r for r in tables if len(r.rows) < (1 << r.scope.bit_count())]
    if not tables:
        return 0
    eqs = [affine_rows(r) for r in tables]
    if None not in eqs:
        chart = full(n)
        for rows in eqs:
            for v,b in rows:
                chart = chart.pin(v,b)
                if chart is None:
                    return None
        stats["affine"] += 1
        return chart.offset & active
    binary = [binary_rows(r) for r in tables]
    if None not in binary:
        answer = two_sat(n, [c for cs in binary for c in cs])
        stats["binary"] += 1
        return None if answer is None else sum(1 << (i-1) for i in answer) & active
    found = operation(n,active,tables)
    if found is None:
        return STUCK
    s, ors, a, b = found
    p = selector_word(tables,s,ors)
    if p is None:
        return None
    stats["pins"] += s.bit_count()
    stats["splits"] += int(bool(a and b))
    pinned = [r.pin(s,p) for r in tables]
    assert all(len(r.rows) == len(r.project(a).rows)*len(r.project(b).rows) for r in pinned)
    ans = [solve(n,h,[r.project(h) for r in pinned],stats) for h in (a,b) if h]
    if None in ans:
        return None
    if STUCK in ans:
        return STUCK
    return p | sum(ans)


def valid(tables, x):
    return all((r.scope & x) in r.rows for r in tables)


def small_controls():
    rng = Random(514)
    tests = raw_tests = 0
    for _ in range(60):
        n = 5
        sites = (1 << n)-1
        tables = []
        for j in range(4):
            scope = sum(1 << i for i in rng.sample(range(n),3))
            rows = frozenset(x for x in subsets(scope) if rng.randrange(3))
            tables.append(Table(scope,rows or frozenset((0,))))
        op = operation(n,sites,tables)
        reachable = {x for x in subsets(sites) if valid(tables,x)}
        if op is not None:
            s,ors,a,b = op
            p = selector_word(tables,s,ors)
            if p is None:
                assert not reachable
            else:
                assert all(valid(tables,(x & ~s) | p) for x in reachable)
                pinned = [r.pin(s,p) for r in tables]
                assert all(len(r.rows) == len(r.project(a).rows)*len(r.project(b).rows) for r in pinned)
            d = selector_word(tables,s,ors,dominate=True)
            qualifies = [y for y in subsets(s) if all(
                not valid([r],x) or valid([r], (x & ~s) | y) for x in subsets(sites) for r in tables)]
            assert (d is None) == (not qualifies)
            if d is not None:
                assert d in qualifies
            raw_tests += 1
        result = solve(n,sites,tables,Counter())
        assert result is STUCK or (result is None and not reachable) or result in reachable
        tests += 1
    # The least projection on one selector is usable for SAT, but no choice
    # dominates both the pin-to-one and the implication on every raw word.
    rs = [table((0,),lambda x:x), table((0,1),lambda s,x:not s or not x)]
    assert selector_word(rs,1,0) == 1 and selector_word(rs,1,0,dominate=True) is None
    return tests, raw_tests


def mixed_torus(side):
    count = side**2
    rng = Random(4820)
    u = [rng.randrange(2) for _ in range(count)]
    v = [rng.randrange(2) for _ in range(count)]
    tables = [table((0,),lambda s:s)]
    even = [i for i in range(count) if (i%side+i//side)%2 == 0]
    for i,j in zip(even,even[1:]+even[:1]):
        tables.append(table((i,j),lambda a,b:not a or b))
    for i in range(count):
        x,y = i%side,i//side
        right, up = (x+1)%side+side*y, x+side*((y+1)%side)
        target = u[i] ^ u[right] ^ u[up]
        tables.append(table((count+i,count+right,count+up),lambda x,y,z:(x^y^z) == target))
        for j in (right,up):
            parity = u[i] ^ u[j]
            corner = (1-v[i], v[j])
            tables.append(table((i,count+i,count+j),lambda s,x,y:not s or (x^y) == parity))
            tables.append(table((i,2*count+i,2*count+j),lambda s,x,y:not s or (x,y) != corner))
            if j == right:
                tables.append(table((2*count+i,2*count+j),lambda x,y:(x,y) != corner))
    stats = Counter()
    n = 3*count
    ans = solve(n,(1 << n)-1,tables,stats)
    assert isinstance(ans,int) and valid(tables,ans) and all(ans >> i & 1 for i in even)
    assert stats["pins"] > 0
    # Distinct components can also be split when no site takes a semilattice:
    # each exact-one relation allows only uniform projections on its scope.
    bare = [table((0,1,2),lambda *xs:sum(xs)==1), table((3,4,5),lambda *xs:sum(xs)==1)]
    op = operation(6,63,bare)
    assert op and op[0] == 0 and {op[2],op[3]} == {7,56}
    return len(tables), stats


def exact_control():
    for signs in product((0,1),repeat=3):
        e = table((0,1,2),lambda *xs:sum(x ^ b for x,b in zip(xs,signs)) == 1)
        assert set(possible_flags(e,3)) == {0,63}
        assert affine_rows(e) is None and binary_rows(e) is None
    base = [table((3,4,5),lambda a,b,c:a+b+c==1)]
    for i in range(3):
        base.append(table((3+i,i,6+i),lambda s,l,r:s+1-l+r==1))
    for old in range(8):
        assert min(sum(not valid([r],old | y << 3) for r in base) for y in range(64)) == int(old == 0)
    assert operation(9,511,base) is None and solve(9,511,base,Counter()) is STUCK
    support = []
    for scope in ((0,1,2),(3,1,2),(0,4,5),(3,4,5)):
        support.append(table(scope,lambda x,y,z:x+y+z == 1))
    for old in (0,1):
        assert any(valid(support,old | y << 1) for y in range(32))
    assert operation(6,63,support) is None


def higher_arity_controls():
    # At a binary-stuck component the same three binary minors determine
    # the output on all six nonconstant triples, hence at most eight tables.
    candidates = []
    for outputs in range(64):
        ternary = 128 | outputs << 1  # idempotence fixes f(000)=0, f(111)=1.
        def apply(x,y,z):
            return (ternary >> (x+2*y+4*z)) & 1
        minors = [[apply(*(a if j == i else b for j in range(3))) for a,b in product((0,1),repeat=2)]
                  for i in range(3)]
        if all(tab in ([0,0,1,1],[0,1,0,1]) for tab in minors):
            candidates.append(ternary)
    assert len(candidates) == 8
    classified = 0
    for signature in range(1,256):
        relation = Table(7,frozenset(x for x in range(8) if signature >> x & 1))
        if set(possible_flags(relation,3)) != {0,63}:
            continue
        for mode in ("majority","minority"):
            if mode == "majority":
                closed = all(((x & y) | (x & z) | (y & z)) in relation.rows
                             for x,y,z in product(relation.rows,repeat=3))
                assert closed == (binary_rows(relation) is not None)
            else:
                closed = all((x^y^z) in relation.rows for x,y,z in product(relation.rows,repeat=3))
                assert closed == (affine_rows(relation) is not None)
        classified += 1
    tested = 0
    for arity in range(1,5):
        end = (1 << arity)-1
        # Empty-bin partitions identify the three site truth tables and
        # force complementary values at complementary subsets.
        pairs = [(i,end^i) for i in range(1,end) if i < (end^i)]
        found = []
        for flags in range(1 << len(pairs)):
            f = [0]*(end+1)
            f[end] = 1
            for k,(a,b) in enumerate(pairs):
                f[a] = (flags >> k) & 1
                f[b] = 1-f[a]
            if all(f[x]+f[y]+f[end^x^y] == 1 for x in range(end+1) for y in subsets(end^x)):
                found.append(tuple(f))
            tested += 1
        assert set(found) == {tuple((x >> i) & 1 for x in range(end+1)) for i in range(arity)}
    return classified, tested


if __name__ == "__main__":
    n, raw = small_controls()
    count, stats = mixed_torus(4)
    exact_control()
    c, t = higher_arity_controls()
    print(f"{n} five-site instances versus enumeration, including {raw} canonical-fibre/raw tests.")
    print(f"48-site torus, {count} tables; solver trace {dict(stats)}.")
    print("Eight signed exactly-one tables, all 512 lifted words, and the no-degree-one attachment passed.")
    print(f"{c} binary-stuck local tables and {t} complement-symmetric set functions through arity four.")
