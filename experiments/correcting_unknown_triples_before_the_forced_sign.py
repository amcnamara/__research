"""The reader sees numbered ternary rows and uses no solution or group hints.

Z3 implements exhaustive bounded patch tests compactly. For the mathematical
clock one may enumerate assignments in each fixed-radius ball. The LP
branching routine uses only bipartite matchings and exact integer costs.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random

import networkx as nx
import z3

from learning_a_hidden_pairing_before_the_public_hash import (
    actual, eval_word, false, linear, parity, possible, violates,
)


def canon(c):
    return tuple(sorted(c, key=abs))


def scope(c):
    return frozenset(map(abs, c))


def sign(x):
    return -1 if x < 0 else 1


def protect(g, c):
    return any(a in g for a in c) and any(-a in g for a in c)


def protects_at(g, i, c):
    return i in scope(c) and i in scope(g) and protect(g, c)


def eqs(g):
    return tuple(false(g[0]) ^ false(x) for x in g[1:])


def signed_forms(vs):
    head, *tail = sorted(vs)
    for values in product((1, -1), repeat=len(tail)):
        yield (head, *(x*s for x, s in zip(tail, values)))


def preprocess(n, cs, withhold_units):
    graph = nx.Graph()
    graph.add_nodes_from(range(1, n+1))
    for c in cs:
        assert len(c) == len(scope(c)) == 3 and scope(c) <= graph.nodes
        graph.add_edges_from(combinations(sorted(scope(c)), 2))
    # Public optional omission of every clause of an explicit unary packet.
    omitted = set()
    if withhold_units:
        units = defaultdict(set)
        for c in cs:
            for anchor in c:
                units[anchor, scope(c)].add(c)
        for rows in units.values():
            if len(rows) == 4:
                omitted.update(rows)
    table = defaultdict(set)
    for c in set(cs)-omitted:
        table[scope(c), sum(x < 0 for x in c) % 2].add(c)
    packets = []
    reserved = set()
    for sites, bit in sorted(table, key=lambda k: (sorted(k[0]), k[1])):
        if not sites & reserved and len(table[sites, bit]) == 4:
            packets.append((sites, sum(1 << i for i in sites) | (1 ^ bit)))
            reserved.update(sites)
    rows = {tuple(v for v in c if abs(v) not in reserved) for c in set(cs)-omitted}
    rows = sorted(c for c in rows if len(c) >= 2)
    return graph, set(graph)-reserved, packets, rows, len(omitted)


def labels(graph, free):
    allsets = {frozenset((i,)) for i in free}
    for x in sorted(free):
        adj = sorted(set(graph[x]) & free)
        for r in (1, 2):
            for q in combinations(adj, r):
                allsets.add(frozenset((x, *q)))
    return sorted(g for vs in allsets for g in signed_forms(vs))


def release(blocks, rows, inner, dist):
    """An alternative need only offend whole switches selected for release."""
    s = z3.Solver()
    x = {i: z3.Bool('v'+str(i)) for g in blocks for i in scope(g)}
    val = lambda j: x[j] if j > 0 else z3.Not(x[-j])
    broken = {}
    for g in blocks:
        bad = z3.Or([val(g[0]) != val(y) for y in g[1:]])
        if scope(g) <= inner and len(g) > 1:
            broken[g] = bad
        else:
            s.add(z3.Not(bad))
    if not broken:
        return None
    s.add(z3.Or(list(broken.values())), z3.AtMost(*broken.values(), 5))
    # The diameter here is in the original primal graph.
    for a, b in combinations(broken, 2):
        if any(dist[i].get(j, 41) > 40 for i in scope(a) for j in scope(b)):
            s.add(z3.Or(z3.Not(broken[a]), z3.Not(broken[b])))
    for c in rows:
        s.add(z3.Or([val(j) for j in c]))
    if s.check() == z3.unsat:
        return None
    m = s.model()
    return tuple(g for g in broken if z3.is_true(m.eval(broken[g], model_completion=True)))


def read_lists(graph, free, rows, radius, stats):
    universe = labels(graph, free)
    dist = dict(nx.all_pairs_shortest_path_length(graph, cutoff=radius+12))
    # Reuse equal balls and equal interiors.
    buckets = defaultdict(set)
    for i in sorted(free):
        buckets[tuple(frozenset(v for v, d in dist[i].items() if d <= radius+t)
                      for t in (0, 5, 10))].add(i)
    result = {i: set() for i in free}
    for (inner, edge, sphere), centers in buckets.items():
        local = [c for c in rows if scope(c) & edge]
        choices = {g: z3.Bool('p'+str(j)) for j, g in enumerate(universe)
                   if scope(g) & sphere}
        at = defaultdict(list)
        for g in choices:
            for i in scope(g):
                at[i].append(g)
        s = z3.Solver()
        for i, gs in at.items():
            s.add(z3.AtMost(*[choices[g] for g in gs], 1))
            if i in sphere:
                s.add(z3.Or([choices[g] for g in gs]))
        for c in local:
            s.add(z3.Or([choices[g] for i in scope(c) for g in at[i] if protect(g, c)]))
        while True:
            more = [choices[g] for i in sorted(centers) for g in at[i] if g not in result[i]]
            s.add(z3.Or(more))
            stat = s.check()
            if stat == z3.unsat:
                break
            assert stat == z3.sat
            m = s.model()
            candidate = sorted(g for g, b in choices.items()
                               if z3.is_true(m.eval(b, model_completion=True)))
            broken = release(candidate, local, inner, dist)
            if broken:
                # Same affected groups and all neighboring groups reproduce
                # the same release, independently of the rest of the ball.
                changed = set().union(*map(scope, broken))
                zoned = changed.union(*(scope(c) for c in local if scope(c) & changed))
                s.add(z3.Or([z3.Not(choices[g]) for g in candidate if scope(g) & zoned]))
                stats['release'] += 1
            else:
                for g in candidate:
                    for i in scope(g) & centers:
                        result[i].add(g)
                stats['rigid'] += 1
        assert all(len(result[i]) <= 2 for i in centers)
    return {v: tuple(sorted(gs)) for v, gs in result.items()}


def pair_graph(domain, rows):
    """One Boolean variable per nonempty list.

    Join the selected literal pair for each OR. To delete a variable cover
    both its signed vertices. Loops encode ordinary units.
    """
    vs = sorted(i for i, gs in domain.items() if gs)
    edges = {(-i, i) for i in vs}
    def atom(i, cond):
        gs = domain[i]
        vals = [cond(gs[0]), cond(gs[-1])]
        if vals[0] == vals[1]:
            return vals[0]
        return i if vals[1] else -i
    const = 0
    def either(x, y):
        nonlocal const
        if x is True or y is True:
            return
        if x is False and y is False:
            const += 1
            return
        if x is False:
            x = y
        if y is False:
            y = x
        edges.add(tuple(sorted((x, y))))
    for i in vs:
        for g in domain[i]:
            for j in scope(g)-{i}:
                either(atom(i, lambda h: h != g),
                       bool(domain[j]) and atom(j, lambda h: h == g))
    for c in rows:
        if any(not domain[i] for i in scope(c)):
            continue
        # For a protected row a reporting site always has an opposite mate.
        ask = [atom(i, lambda g: protects_at(g, i, c)) for i in sorted(scope(c))]
        if len(ask) == 2:
            for p in ask:
                either(p, p)
        else:
            for a, b in combinations(ask, 2):
                either(a, b)
    return vs, frozenset(edges), const


def cover(edges, limit):
    """Branch above the LP lower bound. Twice the LP value is a matching."""
    @lru_cache(None)
    def lp(es):
        g = nx.Graph()
        for x, y in sorted(es):
            g.add_edge((0, x), (1, y))
            g.add_edge((1, x), (0, y))
        if not g:
            return 0
        return len(nx.bipartite.maximum_matching(g, [p for p in g if p[0] == 0]))//2

    def rec(es, k):
        val = lp(es)
        if val > 2*k:
            return None
        if not es:
            return set()
        # A loop forces its vertex. Otherwise if fixing a vertex to 1 is
        # LP optimal, persistency makes this branch sufficient.
        def use(x):
            return frozenset(e for e in es if x not in e)
        for x in sorted({j for e in es for j in e}):
            cut = use(x)
            if (x, x) in es or 2+lp(cut) == val:
                sol = rec(cut, k-1)
                return None if sol is None else sol | {x}
        # Both branches now decrease k-LP by at least 1/2.
        for x in min(es):
            sol = rec(use(x), k-1)
            if sol is not None:
                return sol | {x}
        return None

    return rec(edges, limit)


def select(domain, rows, limit):
    vs, edges, const = pair_graph(domain, rows)
    for k in range(limit+1):
        sol = cover(edges, len(vs)+k)
        if sol is not None:
            assert all(u in sol or v in sol for u, v in edges)
            read = {i: domain[i][-1 if i in sol else 0] for i in vs}
            blocks = sorted(g for g in set(read.values())
                            if all(read.get(i) == g for i in scope(g)))
            return blocks, k, const
    raise ArithmeticError("cover clock")


def link_rows(g, l):
    """The clauses of g OR l, for triples meeting in one site."""
    k, = scope(g) & scope(l)
    def arms(g):
        s = 1 if k in g else -1
        return [x*s for x in g if abs(x) != k]
    return {canon((k*t, -t*x, -t*y)) for t, x, y in product(
        (1, -1), arms(g), arms(l))}


def ring(k):
    # X_i: a=b=c. Y_i: a=not b=c_previous. Require X_i OR Y_{i+1}.
    rows = set()
    for i in range(k):
        j = 3*i
        h = 3*((i+1) % k)
        rows.update(link_rows((j+1, j+2, j+3), (j+3, h+1, -h-2)))
    return rows


def unary(bit, j, k):
    return {canon((bit, a*j, b*k)) for a, b in product((-1, 1), repeat=2)}


def rename(n, cs, seed):
    rng = Random(seed)
    loc = [i*rng.choice((-1, 1)) for i in range(1, n+1)]
    rng.shuffle(loc)
    return {canon(tuple(sign(j)*loc[abs(j)-1] for j in c)) for c in cs}


def prepare(n, cs, omit, stats):
    g, free, packets, rows, omit_count = preprocess(n, cs, omit)
    stats['omitted'] = omit_count
    stats['packets'] = len(packets)
    short = read_lists(g, free, rows, 200, stats)
    if max((max(ds.values()) for _, ds in nx.all_pairs_shortest_path_length(g)), default=0) <= 200:
        long = short
    else:
        long = read_lists(g, free, rows, 400, stats)
    for s in (0, 1, 2):
        stats['domain'+str(s)] = sum(len(g) == s for g in long.values())
    Y, k, empty = select(long, rows, 6)
    stats['deletion'] = k
    stats['empty'] = empty
    return Y, short, packets


def flat(n, pins, blocks, packet=()):
    out = (1, tuple(1 << i for i in range(1, n+1)))
    return linear(out, [*[(1 << i) ^ value for i, value in pins.items()],
                        *(x for g in blocks for x in eqs(g)), *packet])


def first_failure(f, cs):
    return next((c for c in sorted(cs) if possible(f, c)), None)


def repair(n, cs, Y, short, packets, pivot_cap, stats, force=True):
    links = {}
    for g in Y:
        links[g] = []
        if len(g) == 3 and force:
            for k in sorted(scope(g)):
                for l in short[k]:
                    if len(l) == 3 and len(scope(g) & scope(l)) == 1 and link_rows(g, l) <= cs:
                        links[g].append(l)
    stats['links'] = sum(map(len, links.values()))
    packet = [x for vs, x in packets]
    holes = sorted(c for c in cs if not any(protect(g, c) for g in Y)
                   and not any(scope(c) == s and
                               sum(x < 0 for x in c) % 2 != (b & 1)
                               for s, b in packets))
    sites = sorted(set().union(*map(scope, holes)))
    stats['hole sites'] = len(sites)
    if len(sites) > pivot_cap:
        return None
    best = None

    def branch(pins, E):
        nonlocal best
        stats['calls'] += 1
        E = set(E)
        def guess(i, name):
            if len(pins) >= pivot_cap:
                stats['clock'] += 1
            else:
                stats[name] += 1
                for h in (0, 1):
                    branch({**pins, i: h}, E)
        while True:
            f = flat(n, pins, sorted(E), packet)
            if f is None:
                return
            # The equations on reserved sites are disjoint from all labels.
            dropped = [g for g in Y if linear(f, eqs(g)) is None]
            more = {l for g in dropped for l in links[g]} - E
            if not more:
                break
            E.update(more)
            stats['propagated'] = max(stats['propagated'], len(E))
        keep = [g for g in Y if g not in dropped]
        stats['dropped'] = max(stats['dropped'], len(dropped))
        only = flat(n, pins, sorted(E))
        def vector(i):
            return sum(((x >> i) & 1) << j for j, x in enumerate(only[1]))
        seen = {}
        for g in keep:
            for i in sorted(scope(g)):
                v = vector(i)
                if v and v in seen and seen[v] != g:
                    return guess(i, 'shared')
                seen[v] = g
        h = linear(f, [x for g in keep for x in eqs(g)])
        assert h is not None
        c = first_failure(h, cs)
        if c is None:
            stats['flat'] += 1
            if best is None or len(h[1]) > len(best[1]):
                best = h
                stats['best pins'] = len(pins)
            return
        fresh = [i for i in sorted(scope(c)) if vector(i)]
        outside = [i for i in fresh if not any(i in scope(t) for t in E)]
        if outside or fresh:
            return guess((outside or fresh)[0], 'uncovered')

    for comb in product((0, 1), repeat=len(sites)):
        p = dict(zip(sites, comb))
        if any(all(p[abs(a)] == int(a < 0) for a in c) for c in holes):
            continue
        branch(p, ())
    return best


def table(f):
    return {eval_word(f, j) >> 1 for j in range(1 << len(f[1]))}


def all_words(n, cs):
    return {x for x in range(1 << n) if not any(violates(2*x+1, c) for c in cs)}


def describe(n, cs, cap, omit=False, force=True):
    st = Counter()
    Y, short, packets = prepare(n, cs, omit, st)
    best = repair(n, cs, Y, short, packets, cap, st, force)
    if best:
        assert first_failure(best, cs) is None
    return best, st


def bi_matrices(a, b):
    """Enumerate doubly ordered subcubic matrices, not isomorphism classes.

    Rows nonincreasing as integers. Column prefixes nonincreasing
    in order from the high bit to the low bit.
    """
    options = [v for v in range(1, 1 << b) if v.bit_count() <= 3]
    def rec(rows, once, twice, thrice, split):
        left = a-len(rows)
        if b-once.bit_count() > left*3:
            return
        if not left:
            yield rows
            return
        for w in options:
            if rows and w > rows[-1]:
                break
            # The bit just above j may be 0 with j set only on a strict split.
            if w & thrice or w & ~(w >> 1 | split):
                continue
            yield from rec((*rows, w), once | w, twice | (once & w), thrice | (twice & w),
                           split | (w ^ (w >> 1)))
    yield from rec((), 0, 0, 0, 1 << (b-1))


def escape(rows):
    """Smallest sufficient release using an acyclic exterior on either shore."""
    n = len(rows)
    b = max(rows).bit_length()
    cols = tuple(sum(((v >> j) & 1) << i for i, v in enumerate(rows)) for j in range(b))
    for v in range(1, min(n, b, 5)+1):
        for shore, opp in ((rows, cols), (cols, rows)):
            for js in combinations(range(len(shore)), v):
                reach = 0
                A = 0
                for i in js:
                    reach |= shore[i]
                    A |= 1 << i
                # Merge signs of exterior vertices. Seeing two neighbors in
                # the same class means a cycle, which we decline to use.
                roots = [1 << j for j in range(len(opp))]
                for i, r in enumerate(shore):
                    if A >> i & 1 or (reach & r).bit_count() <= 1:
                        continue
                    relevant = [j for j in range(len(opp)) if (reach & r) >> j & 1]
                    if len({roots[j] for j in relevant}) < len(relevant):
                        break
                    group = 0
                    for j in relevant:
                        group |= roots[j]
                    for j in range(len(opp)):
                        if group >> j & 1:
                            roots[j] = group
                else:
                    if any(len({roots[j] for j in range(len(opp)) if shore[i] >> j & 1}) > 1
                           for i in js):
                        return v
    return None


def shape_test(limit):
    total = Counter()
    hardest = ()
    for a in range(1, limit//2+1):
        for b in range(a, min(3*a, limit-a)+1):
            if a == b == 1:
                continue
            for rows in bi_matrices(a, b):
                reach = rows[0]
                for r in range(a):
                    for x in rows:
                        if x & reach:
                            reach |= x
                if reach != (1 << b)-1:
                    continue
                v = escape(rows)
                assert v is not None, rows
                if not total or v > max(total):
                    hardest = rows
                total[v] += 1
    print('overlap matrices', limit, sum(total.values()), sorted(total.items()), hardest)

def mixed_and_four():
    cs = ring(6) | {(a*19, b*20, c*21)
                    for a,b,c in product((-1, 1), repeat=3) if a*b*c == 1}
    cs.update(canon((a*22, -a*23, b*19)) for a,b in product((-1, 1), repeat=2))
    f, stats = describe(23, rename(23, cs, 0), 7)
    assert len(f[1]) == 9 and stats['packets'] == 1 and stats['domain1'] == 2
    print('reserved and erased', len(f[1]), stats['domain1'], stats['domain2'])
    for k in (6, 9, 16):
        n = 6*k+1
        rows = ring(k) | {tuple((abs(x)+3*k)*sign(x) for x in c) for c in ring(k)}
        for r in (0, 3*k):
            rows.update(canon((a*(r+1), a*(r+2), -a*n)) for a in (-1, 1))
        graph, free, _, local, _ = preprocess(n, rows, False)
        dist = dict(nx.all_pairs_shortest_path_length(graph))
        options = []
        for a, b in ((0, 1), (1, 0), (1, 1)):
            gs = []
            for off, mode in zip((0, 3*k), (a, b)):
                for i in range(k):
                    pos = off+3*i+1
                    g = (pos, (-1)**mode*(pos+1), off+3*((i-mode) % k)+3)
                    if i == mode == 0:
                        g += (n,)
                    gs.append(canon(g))
            if a == b == 1:
                gs.append((n,))
            assert sum(map(len, gs)) == n and set().union(*map(scope, gs)) == free
            assert all(any(protect(g, c) for g in gs) for c in rows)
            assert release(gs, local, free, dist) is None
            options.append(next(g for g in gs if n in g))
        assert len(set(options)) == 3
        print('four site limit', k, options)


def deletion_control():
    rng = Random(734)
    total = Counter()
    for n in range(2, 8):
        for trial in range(24):
            E = {(-i, i) for i in range(1, n+1)}
            for _ in range(3*n):
                E.add(tuple(sorted(rng.choice((-1, 1))*rng.randint(1, n) for _ in range(2))))
            best = n
            for t in product((-1, 0, 1), repeat=n):
                if t.count(0) >= best:
                    continue
                if all(any(t[abs(v)-1] != -sign(v) for v in e) for e in E):
                    best = t.count(0)
            if best:
                assert cover(frozenset(E), n+best-1) is None
            S = cover(frozenset(E), n+best)
            assert len(S) == n+best and all(S.intersection(e) for e in E)
            total[best] += 1
    print('deletion', sum(total.values()), sorted(total.items()))


def exact_average():
    # In the forced 18-name case the solution set has five free bits,
    # the returned family three. Its coset need not pass through zero.
    from fractions import Fraction as F
    mass = {(0, 0): F(1)}
    forced, hits = F(), F()
    q = 32
    for m in range(q):
        cost = F(q-4, q*q) + (F(4, q) if m == 0 else 0)
        nxt = Counter()
        for (r, t), w in mass.items():
            sign = F(1, 1 << ((1 << (5-r))-1))
            forced += cost*w*F(1 << r, 1 << m)*sign
            hits += cost*w*F(1 << t, 1 << m)*sign
            same = F(1 << r, 32)
            still = F(1 << t, 8)
            assert same <= still
            if same:
                nxt[r, t] += w*same
            if still > same:
                nxt[r+1, t] += w*(still-same)
            if still < 1:
                nxt[r+1, t+1] += w*(1-still)
        mass = nxt
        assert sum(mass.values()) == 1
    print('whole ordinary law', forced, hits, float(hits/forced))


def ring_tests():
    for k in (4, 5):
        graph, free, _, rows, _ = preprocess(3*k, ring(k), False)
        st = Counter()
        assert not any(read_lists(graph, free, rows, 200, st).values())
        print('small release', k, st['release'])
    for k in (6, 12, 24):
        moved = []
        for b in (0, 1):
            n = 3*k
            cs = ring(k) | unary(1, 6, 9) | unary((-1)**b*2, 6, 9)
            cs = rename(n, cs, 821)
            st = Counter()
            Y, short, packets = prepare(n, cs, True, st)
            assert len(Y) == k and st['domain2'] == n
            best = repair(n, cs, Y, short, packets, 6, st)
            assert best and len(best[1]) == k-3 and st['best pins'] == 4
            assert st['links'] == k and first_failure(best, cs) is None
            naive = Counter()
            local = repair(n, cs, Y, short, packets, 6, naive, False)
            assert bool(local) == (st['propagated'] == 0)
            moved.append(st['propagated'])
            print('ring', k, b, n, len(cs), len(best[1]), st['best pins'],
                  st['propagated'], naive['clock'])
            if k == 6:
                words = all_words(n, cs)
                assert len(words) == 32 and table(best) < words
                if moved[-1]:
                    from one_activation_body_for_all_hashes_and_parity_masks import Alphabet
                    from charging_free_extensions_to_orient_public_signed_clauses import rank
                    field = Alphabet(n)
                    assert rank([field.tag(x, 24) for x in words]) == len(words)
                    sol = next(iter(words))
                    assert rank([x ^ sol for x in words]) == 5
                    assert actual(n, sorted(cs), best, words) == 20
                    exact_average()
        assert sorted(moved) == [0, k]
    # Opposite literals, both requested values for the same variable.
    no = ring(6) | unary(1, 6, 9) | unary(-1, 6, 9)
    assert describe(18, rename(18, no, 827), 6, True)[0] is None
    print('opposite pin refused')


if __name__ == '__main__':
    shape_test(14)
    deletion_control()
    mixed_and_four()
    ring_tests()
