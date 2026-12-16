"""Recover a large affine family from signed triples alone.

Row integers contain the constant in bit zero, variable j in bit j.
A chart uses a base point (including bit zero) and independent directions.
Only the small controls enumerate the actual solution set.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import networkx as nx
import numpy as np

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody, parity


def fix(flat, form):
    """Intersect an affine chart with form == 0."""
    x, ds = flat
    ps = [y for y in ds if parity(y & form)]
    if not ps:
        return None if parity(x & form) else flat
    z = ps[0]
    return (x ^ (z if parity(x & form) else 0),
            tuple(y ^ (z if parity(y & form) else 0) for y in ds if y != z))


def linear(flat, forms):
    for f in forms:
        flat = fix(flat, f)
        if flat is None:
            return None
    return flat


def false(lit):
    return (1 << abs(lit)) | int(lit < 0)


def possible(flat, guard):
    return linear(flat, map(false, guard)) is not None


def violates(x, guard):
    return not any(parity(x & false(a)) for a in guard)


def eval_word(flat, index):
    x, ds = flat
    for i, d in enumerate(ds):
        if index >> i & 1:
            x ^= d
    return x


def pins(at, names):
    return [(1 << j) | ((at >> j) & 1) for j in sorted(names)]


def unpack(n, clauses):
    """Recover the core from full parity packets. Leave other names free."""
    seen = defaultdict(set)
    for c in clauses:
        inds = sum(1 << abs(j) for j in c)
        assert len(c) == inds.bit_count() == 3 and inds < 2 << n
        s = sum(1 << -j for j in c if j < 0)
        seen[inds | parity(s)].add(s)
    core = 0
    eqs = []
    for form, masks in seen.items():
        if len(masks) == 4:
            core |= form & ~1
            eqs.append(form ^ 1)
    sites = {j for j in range(1, n+1) if core >> j & 1}
    flat = linear((1, tuple(1 << j for j in sorted(sites))), eqs)
    part = [(tuple(a for a in c if abs(a) in sites),
             tuple(a for a in c if abs(a) not in sites)) for c in clauses]
    return flat, set(range(1, n+1)) - sites, part


def probes(d, cap):
    """AGHP Construction 3, including multiplier zero. Or all words if cheaper."""
    if cap == 0:
        yield 0
        return
    if d <= 2*cap:
        yield from range(1 << d)
        return
    field = Alphabet(((d << cap)-1).bit_length())
    if d <= 2*field.degree:
        yield from range(1 << d)
        return
    for x in range(field.q):
        rows = [0]*field.degree
        a = 1
        for j in range(d):
            for i in range(field.degree):
                rows[i] |= ((a >> i) & 1) << j
            a = field.mul(a, x)
        for y in range(field.q):
            yield eval_word((0, rows), y)


def edge(a, b):
    return tuple(sorted((abs(a), abs(b))))


def need(a, b):
    return int((a < 0) == (b < 0))


def learn(at, part):
    counts = defaultdict(Counter)
    for g, c in part:
        if violates(at, g):
            for a, b in combinations(c, 2):
                counts[edge(a, b)][need(a, b)] += 1
    graph = nx.Graph()
    for pair, ctr in sorted(counts.items()):
        graph.add_edge(*pair, weight=max(ctr.values()))
    # Drop the signs. Neither subsequent step assumes these are the right ones.
    return frozenset(edge(a, b) for a, b in nx.max_weight_matching(graph))


def requests(part, pairs):
    none, by_edge = [], defaultdict(list)
    for g, c in part:
        for a, b in combinations(c, 2):
            if edge(a, b) in pairs:
                by_edge[edge(a, b)].append((need(a, b), g, c))
                break
        else:
            none.append((g, c))
    tests = [g for g, c in none]
    for rs in by_edge.values():
        tests.extend(u+v for (j, u, _), (k, v, _) in combinations(rs, 2) if j != k)
    return none, by_edge, tuple(tests)


def prune(flat, cap, tests):
    """Fix entire forbidden-event pattern by revealing at most cap forms."""
    for i, g in enumerate(tests):
        bad = linear(flat, map(false, g))
        if bad is None or len(bad[1]) == len(flat[1]):
            continue
        spent = len(flat[1])-len(bad[1])
        if spent <= cap:
            for bs in product((0, 1), repeat=len(g)):
                child = linear(flat, (false(a) ^ b for a, b in zip(g, bs)))
                if child is not None:
                    yield from prune(child, cap-spent, tests[i+1:])
        return
    yield flat


def satisfy(at, c):
    return any(abs(j) in at and at[abs(j)] == int(j > 0) for j in c)


def propagate(at, active, cap):
    while len(at) <= cap:
        before = len(at)
        for c in active:
            if satisfy(at, c):
                continue
            u = [a for a in c if abs(a) not in at]
            if not u:
                return False
            if len(u) == 1:
                at[abs(u[0])] = int(u[0] > 0)
        if before == len(at):
            return True
    return False


def rebuild(flat, free, part, none, by_edge, cap, stats, w):
    active = [c for g, c in part if violates(w, g)]
    start = {abs(a) for g, c in none if violates(w, g) for a in c}
    demand = {e: {s for s, g, c in rs if violates(w, g)} for e, rs in by_edge.items()}
    for e, rs in by_edge.items():
        if len(demand[e]) == 2:
            stats['conflict'] += 1
            start.update(abs(a) for _, g, c in rs if violates(w, g) for a in c)
    if len(start) > cap:
        return
    for values in product((0, 1), repeat=len(start)):
        at = dict(zip(sorted(start), values))
        if not propagate(at, active, cap):
            continue
        stats['longest unit chain'] = max(stats['longest unit chain'], len(at)-len(start))
        for (a, b), reqs in demand.items():
            if (a in at) != (b in at):
                if a in at:
                    a, b = b, a
                at[a] = at[b] ^ next(iter(reqs), 0)
                stats['complete partial pair'] += 1
        touched = {abs(j) for g, c in part if any(abs(i) in at for i in c) for j in g}
        chart = linear(flat, pins(w, touched))
        free_dirs = tuple(1 << j for j in sorted(free - at.keys()))
        out = (chart[0] | sum(v << j for j, v in at.items()), chart[1]+free_dirs)
        for (a, b), rs in by_edge.items():
            if a in at:
                continue
            live = [(s, g) for s, g, c in rs if possible(chart, g)]
            if len(set(s for s, g in live)) == 2:
                s, g = live[0]
                assert len(g) == 1
                gain = false(g[0]) ^ s
                stats['varying'] += 1
            else:
                gain = live[0][0] if live else 0
            out = fix(out, (1 << a) | (1 << b) | gain)
        # Decisive final check covers the full product, even on failed promises.
        if out and not any(possible(out, g+c) for g, c in part):
            yield out


def solve(n, clauses, hit, codim, cap, first_only=False):
    degree = max(Counter(abs(a) for c in clauses for a in c).values(), default=0)
    flat, free, part = unpack(n, clauses)
    best, visited, stats = None, set(), Counter()
    if flat is not None:
        for j in probes(len(flat[1]), hit):
            stats['probes'] += 1
            pairs = learn(eval_word(flat, j), part)
            if pairs in visited:
                continue
            visited.add(pairs)
            none, by_edge, tests = requests(part, pairs)
            for small in prune(flat, codim, tests):
                stats['leaves'] += 1
                # Conflict status need not fix all unit clauses. Price the
                # second hit unless deliberately testing the earlier rule.
                reps = probes(len(small[1]), 0 if first_only else 2*degree*cap)
                for i in reps:
                    w = eval_word(small, i)
                    for out in rebuild(small, free, part, none, by_edge, cap, stats, w):
                        if best is None or len(best[1]) < len(out[1]):
                            best = out
    stats['matchings'] = len(visited)
    return best, stats


def packet(i, j, k, p):
    return [(i*(-1)**x, j*(-1)**y, k*(-1)**(x ^ y ^ p ^ 1))
            for x, y in product((0, 1), repeat=2)]


def cell(t):
    # 1 and 2 both equal 3+4. No complete packet on the last pair.
    core = packet(1, 3, 4, 0) + packet(2, 3, 4, 0)
    if t == "selector":
        return 7, core+[(1, -5, 6), (1, 5, -6), (-2, -6, 7), (-2, 6, -7)]
    if t == "chain":
        return 8, core+[(a, b, j) for j in (5, 6) for a, b in [(1, 2), (-1, -2)]]+[
            (-5, -6, 7), (-5, -7, 8)]
    move = [(1, -5, 6), (1, 5, -6), (-2, 5, 6), (-2, -5, -6)]
    if t == "pure":
        return 6, core+move
    if t == "defect":
        return 7, core+move+[(3, -5, 7)]
    if t == "conflict":
        return 6, core+move+[(3, -5, 6)]
    if t == "partial":
        return 6, core+[(1, 5, 6), (-1, 5, 6), (1, 2, 5), (-1, -2, 5)]
    if t == "dead":
        return 6, core+move+packet(1, 3, 4, 1)
    raise ValueError(t)


def scrambled(count, t, seed):
    n, rows = cell(t)
    rng = Random(seed)
    names = [0]+rng.sample(range(1, count*n+1), count*n)
    names = [j*rng.choice((1, -1)) for j in names]
    raw = [tuple(names[n*i+abs(a)] * (1 if a > 0 else -1)
                 for a in rng.sample(c, 3))
           for i in range(count) for c in rows]
    return count*n, tuple(rng.sample(raw, len(raw)))


def actual(n, cs, out, words):
    rng = Random(275)
    body = HashBody(n, cs)
    allflat = {eval_word(out, j) >> 1 for j in range(1 << len(out[1]))}
    seen = Counter()
    for _ in range(1600):
        u, v = rng.randrange(body.q), rng.randrange(body.q)
        m = u if v >= 4 else 0
        rows = [rng.randrange(2 << n) for _ in range(body.q-1)]
        b = rng.randrange(1 << body.D)
        sliced = linear(out, rows[:m])
        ys = {x for x in words if not any(parity((2*x+1) & r) for r in rows[:m])}
        ok = sliced is not None
        assert ok == bool(ys & allflat)
        x = (sliced if ok else out)[0] >> 1
        signs = {parity(b & body.field.tag(y, body.t)) for y in ys}
        case = 'dead' if not ys else ('hit' if ok else 'miss', len(signs))
        if seen[case]:
            continue
        for z in (0, 1):
            h = body.history(u, v, rows, b, z)
            sign = z ^ parity(b & body.field.tag(x, body.t))
            if len(signs) == 1 and ok:
                assert signs == {z ^ sign}
            for j, cs1 in enumerate(public_rows(body, None, h)):
                lifted = body.complete(h, j, [x])
                assert verify(body, h, j, cs1, lifted) == (ok and sign == j)
                seen[case] += 1
            # XOR-compute, multiply by the sign on success and the coin otherwise,
            # uncompute. Full 2^(n+2) columns, Hadamard on the coin.
            ids = np.arange(4 << n)
            perm = ids ^ (4*x + 2*int(ok))
            f = np.where(ids & 2, (-1.)**sign, 1.-2*(ids & 1))
            def coin(t):
                return (t[0::2]+t[1::2], t[0::2]-t[1::2])
            def step(t):
                t = np.stack(coin(t), axis=1).ravel()/np.sqrt(2.)
                t = (t[perm]*f)[perm]
                return np.stack(coin(t), axis=1).ravel()/np.sqrt(2.)
            e0 = np.eye(1, len(ids)).ravel()
            ans = step(e0)
            assert abs(ans[0] - ((-1.)**sign if ok else 0)) < 1.e-12
            vec = np.arange(len(ids), dtype=float)/len(ids)
            assert np.linalg.norm(step(step(vec))-vec) < 1.e-12
    assert set(seen) == {'dead', ('hit', 1), ('hit', 2), ('miss', 1), ('miss', 2)}
    print('actual', body.n, len(body.base), dict(seen))
    return sum(seen.values())


def alternate():
    """Force the M edges touching one omitted N edge and keep the others.

    Test missing partners, isolated edges, paths, cycles including length four.
    Each test uses all length-two paths across the two matchings as constraints,
    and makes both the hidden and the alternate choice protect every clause.
    """
    checks = 0
    for length in range(2, 10):
        for cycle in range(1+int(length >= 4 and length % 2 == 0)):
            edges = [(i, i % length + 1) for i in range(1, length+cycle)]
            for flip in (0, 1):
                for signs in product((0, 1), repeat=len(edges)):
                    n = {edge(*e): s for e, s in zip(edges[flip::2], signs[flip::2])}
                    m = {edge(*e): s for e, s in zip(edges[1-flip::2], signs[1-flip::2])}
                    base = (1, tuple(1 << i for i in range(1, length+1)))
                    def eq(e, gain):
                        return (1 << e[0]) | (1 << e[1]) | gain
                    for ab in n:
                        zone = set(ab)
                        meet = {e for e in m if zone.intersection(e)}
                        zone.update(j for e in meet for j in e)
                        touched = {e for e in n if zone.intersection(e)}
                        zone.update(j for e in touched for j in e)
                        assert len(zone)-len(touched) <= 3
                        broken = {ab}
                        if len(meet) == 2 and len(touched) == 2 and len(zone) == 4:
                            broken = touched
                        forms = [eq(ab, 1 ^ n[ab])]
                        forms.extend(eq(e, m[e]) for e in meet)
                        forms.extend(eq(e, n[e]) for e in n.keys()-broken)
                        extra = linear(base, forms)
                        assert extra is not None
                        # Every triple protected by the broken edge and another
                        # M edge is still safe on the entire alternative chart.
                        for ab1 in broken:
                            for cd in m:
                                if set(ab1) & set(cd):
                                    assert cd in meet
                                    for s in (0, 1):
                                        b, = set(ab1) & set(cd)
                                        a, = set(ab1) - {b}
                                        c, = set(cd) - {b}
                                        clause = (a*(-1)**(s ^ n[ab1] ^ 1),
                                                  b*(-1)**s, c*(-1)**(s ^ m[cd] ^ 1))
                                        assert not possible(extra, clause)
                        checks += 1
    print("local alternatives", checks)


def main():
    alternate()
    # A changing unconflicted guard. The first representative of each leaf
    # activates a false pair clause. Its opposite activates a true pair clause.
    trap = packet(1, 3, 4, 0)+packet(2, 3, 4, 0)+packet(5, 7, 8, 0)+packet(6, 7, 8, 0)
    trap.extend((a, b, j) for j in (9, 10) for a, b in ((5, 6), (-5, -6)))
    trap += [(1, -9, -10), (-1, 9, 10)]
    none, counts = solve(10, trap, 2, 4, 2, first_only=True)
    good, _ = solve(10, trap, 2, 4, 2)
    assert none is None and counts['matchings'] == 1 and len(good[1]) == 2
    assert sum(not any(violates(2*x+1, c) for c in trap) for x in range(1024)) == 8
    print("leaf trap", counts['leaves'], none, len(good[1]))
    trials = 0
    for t in ('pure', 'selector', 'defect', 'conflict', 'partial', 'chain', 'dead'):
        obs = Counter()
        for seed in range(10):
            n, cs = scrambled(1, t, seed)
            words = {x for x in range(1 << n)
                     if not any(violates(2*x+1, c) for c in cs)}
            out, stats = solve(n, cs, 1, 6, 6)
            if t == 'dead':
                assert not words and out is None
                continue
            assert out
            width = len(out[1])
            family = {eval_word(out, j) >> 1 for j in range(1 << width)}
            assert len(family) == 1 << width and family <= words
            obs |= stats
            if t == 'defect' and seed < 2:
                trials += actual(n, cs, out, words)
            if t == 'selector':
                assert width == 3 and len(words) == 16
                a = next(iter(words))
                assert any(i ^ j ^ a not in words for i, j in combinations(words, 2))
            if t == 'pure':
                assert len(family) == len(words) and stats['varying']
        if t != 'dead':
            print(t, n, len(cs), len(words), width, dict(obs))
        if t == 'chain':
            assert obs['longest unit chain'] >= 2
        if t == 'conflict':
            assert obs['conflict']
        if t == 'partial':
            assert obs['complete partial pair']
    print('verified trials', trials)
    n, cs = scrambled(40, 'pure', 8249)
    out, stats = solve(n, cs, 0, 0, 0)
    assert len(out[1]) == 120 and stats['varying'] == 40
    print('growing family', n, len(cs), len(out[1]), dict(stats))
    # Hit unknown prescribed affine codimension three, without enumerating all words.
    d = 31
    ys = list(probes(d, 3))
    rng = Random(827)
    least = len(ys)
    for _ in range(50):
        rows = [rng.randrange(1 << d) for j in range(3)]
        pattern = Counter(tuple(parity(x & r) for r in rows) for x in ys)
        assert len(pattern) == 8
        least = min(least, min(pattern.values()))
    print('hitting family', d, len(ys), least)


if __name__ == '__main__':
    main()
