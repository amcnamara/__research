"""Independent truth-table check of retained parity implications and deletion costs."""
from collections import Counter, defaultdict
from itertools import combinations, product

from bisecting_the_residual_implications_of_hidden_parity_gates import ChainReader


def subs(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def truth(n, rows):
    return {x for x in range(1 << n) if all(x & m != v for m, v in rows)}


def pins(n, H, f, v):
    while True:
        changes = set()
        for m, b in H:
            if (b ^ v) & f & m:
                continue
            left = m & ~f
            if not left:
                return None
            if left.bit_count() == 1:
                changes.add((left, left ^ (b & left)))
        if not changes:
            return f, v
        for i, b in changes:
            if i & f and (v ^ b) & i:
                return None
            f, v = f | i, v | b


def lit(i, value):
    return 2*(i.bit_length()-1) + bool(value & i)


def binary(block, f, v):
    arcs = set()
    for m, b in block:
        if m & f & (v ^ b):
            continue
        pair = m & ~f
        if pair.bit_count() == 2:
            i = pair & -pair
            j = pair ^ i
            arcs.update(((lit(i,b), lit(j,b)^1), (lit(j,b), lit(i,b)^1)))
    return arcs


def flood(arcs, source):
    stack = [source]
    seen = {source}
    while stack:
        i = stack.pop()
        for p, q in arcs:
            if p == i and q not in seen:
                stack.append(q)
                seen.add(q)
    return seen


def local(F, measured, f, v, stats):
    by_scope = defaultdict(set)
    for m, b in measured:
        by_scope[m].add(b)
    gates = {m for m, bs in by_scope.items() if all((m,b) in F for b in bs)}
    sites = 0
    defaults = []
    for m, (p, q) in by_scope.items():
        sites |= m
        if m & f == 0:
            i = m ^ p ^ q
            defaults.append((i, p & i))
    exposed = binary(measured, f, v)
    real = binary([(m,b) for m,b in measured if m in gates], f, v)
    def words(edges):
        return [x for x in subs(sites & ~f) if all(x & m != b for m,b in defaults)
                and all(x>>(p//2)&1 != p&1 or x>>(q//2)&1 == q&1 for p,q in edges)]
    answers = words(exposed)
    assert answers == words(real)
    if not answers:
        return None
    free = sites & ~f
    out = set()
    for j in range(sites.bit_length()):
        if free >> j & 1 and len({x>>j&1 for x in answers}) == 1:
            out.add(lit(1 << j, answers[0]))
    alive = {l for l in range(2*sites.bit_length()) if l not in out and l^1 not in out}
    keep = {(a,b) for a,b in exposed if {a,b} <= alive}
    for p,q in exposed:
        if (p,q) in keep:
            assert q in flood(real & keep, p)
            stats['kept'] += 1
            if (q,p) not in keep:
                assert (p,q) in real
                stats['without reverse'] += 1
            if p not in flood(keep, q):
                assert (p,q) in real
                stats['cross'] += 1
            if (p,q) not in real:
                stats['internal miss'] += 1
        elif q not in flood(real, p):
            stats['removed miss'] += 1
    return keep, out


def inspect(n, H, F, deleted, z):
    assert all((m & ~(b ^ z) & ~deleted).bit_count() <= 1 for m,b in F)
    assert square_span(n,F) == set(H)
    job = ChainReader(n, H)
    sats = truth(n, F)
    assert sats == truth(n,H)
    stats = Counter()
    for f in range(1 << n):
        for v in subs(f):
            actual = [x for x in sats if x & f == v]
            outcome = pins(n,H,f,v)
            def watch(h, gates, done, word, kept, forced):
                assert outcome == (done,word)
                scopes = {i|u|t for i,_,u,t,_ in gates}
                result = local(F, [(m,b) for m,b in H if m in scopes], done, word, stats)
                assert result and result[0] == kept and sum(1<<a for a in result[1]) == forced
            state = job.node(f,v,watch)
            stats[state.answer] += 1
            r = (deleted & ~(f if outcome is None else outcome[0])).bit_count()
            verdict, word = job.trial(r, fixed=f, value=v)
            assert verdict == ('YES' if actual else 'NO')
            assert word in actual if actual else word is None
    print("pins", n, len(sats), dict(sorted(stats.items())))
    return stats


def overlap():
    H = [(7,4),(13,13),(14,8),(14,4),(11,8),(13,8),(7,1),(11,1)]
    for selector,b in ((1,0),(2,1)):
        pair = [(48|selector,b*selector|x) for x in [16,32]]
        rows = H + pair
        hidden = set(rows) - {(7,1)}
        stats = inspect(6,rows,hidden,8 | (selector if b else 0),3)
        assert stats["removed miss"] and stats["internal miss"] and stats["cross"]


def as_vector(n, m, b):
    return sum(1 << x for x in range(1 << n) if x & m == b)


def square_span(n, F):
    # Use evaluations on the whole cube, with no coefficient representation.
    basis = {}
    def reduce(x):
        for k in sorted(basis, reverse=True):
            if x >> k & 1:
                x ^= basis[k]
        return x
    for m,b in F:
        r = reduce(as_vector(n,m,b))
        if r:
            basis[r.bit_length()-1] = r
    return {(m,b) for m in range(1 << n) if m.bit_count() == 3 for b in subs(m)
            if not reduce(as_vector(n,m,b))}


def four_site():
    # At each scope include either no gate or any one of its 12 legal pairs.
    patterns = [[()] + [((m,b),(m,c)) for b,c in combinations(subs(m),2)
                        if (b^c).bit_count()==2] for m in [7,11,13,14]]
    count, total = 0, Counter()
    for choices in product(*patterns):
        system = [t for pair in choices for t in pair]
        vals = [as_vector(4,m,b) ^ as_vector(4,m,c) for p in choices if p for (m,b),(_,c) in [p]]
        span = {0}
        for x in vals:
            span |= {v ^ x for v in span}
        if len(span) == (1 << len(vals)):
            continue
        try:
            job = ChainReader(4,system)
        except ValueError:
            continue
        for missing in system:
            subset = set(system)-{missing}
            if square_span(4,subset) != set(system):
                continue
            count += 1
            groups = []
            for gates in job.gates.values():
                scopes = {i|u|v for i,_,u,v,_ in gates}
                groups.append([(m,b) for m,b in system if m in scopes])
            for f in range(16):
                for v in subs(f):
                    if pins(4,system,f,v)==(f,v):
                        for block in groups:
                            local(subset,block,f,v,total)
    print("four-site omissions", count, dict(sorted(total.items())))
    return count,total


def physical():
    from check_horn_deletions_that_change_under_identical_mixed_rows import masks, hidden
    from bisecting_the_residual_implications_of_hidden_parity_gates import public
    H = [(7,4),(13,13),(14,8),(14,4),(11,8),(13,8),(7,1),(11,1),
         (50,18),(50,34),(49,16),(49,49),(35,0),(35,3),(19,2),(19,19),
         (41,32),(41,1),(38,2),(38,4),(37,1),(37,32),(56,0),(56,48),(21,0),(21,5)]
    for good in [False,True]:
        measured = H + ([(22,18),(22,20)] if good else [(22,16),(22,22)])
        F = set(measured) - {(7,1)}
        assert truth(6,F) == ({62} if good else set())
        inspect(6,measured,F,23,8)
        for seed in [3701,5781]:
            N,rows,variables = hidden(6,masks(6,F),seed)
            logs = []
            ans,w = public(N,rows,4,11,logs)
            assert ans == ("YES" if good else "NO")
            if good:
                # Evaluate every received row independently in the published layout.
                point = (w<<1)|1
                for i in range(N):
                    for j in range(i):
                        if (w>>j) & (w>>i) & 1:
                            point |= 1 << (N+1+i*N+j)
                assert all((r&point).bit_count()%2 == 0 for r in rows)
                old = sum(((a&(1+2*w)).bit_count()%2)<<i for i,a in enumerate(variables[3:9]))
                assert old == 62
            else:
                assert w is None
            print("physical",seed,N,len(rows),ans,[t["steps"] for t in logs])


if __name__ == "__main__":
    overlap()
    physical()
    num,counts = four_site()
    assert num == 2880 and counts['internal miss'] > 0 and counts['cross'] > 0
