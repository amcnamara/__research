"""Same-row transfer test. Source words x are stored with a leading
constant in bit 0. Graph vertices use zero-based indices. Inner names
are one-based. Enumeration and the supplied-product sampler below are
for checking the proof, not steps in the proposed reader.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from random import Random

from correcting_unknown_triples_before_the_forced_sign import (
    canon, link_rows, ring, sign, scope, parity, violates,
)
from learning_a_hidden_pairing_before_the_public_hash import (
    HashBody, public_rows, verify,
)


def tables(n, source, rows):
    """Return lists of local records, as (scope, assignment) bit sets.
    Keep even a failing constant row, with an empty table.
    """
    tabs = []
    def put(ids, passes):
        mask = sum(1 << i for i in ids)
        assert len(ids) == mask.bit_count()
        candidates = (sum(x << i for x, i in zip(bits, ids))
                      for bits in product(range(2), repeat=len(ids)))
        tabs.append([(mask, z) for z in candidates if passes(1 | z)])

    for i in range(1, n+1):
        put((i,), lambda x: True)
    for c in source:
        put(tuple(sorted(scope(c))), lambda x: not violates(x, c))
    aux = n
    for row in rows:
        names = [i for i in range(1, n+1) if row >> i & 1]
        if not names:
            put((), lambda x: not row & 1)
            continue
        a = names[0]
        for b in names[1:]:
            aux += 1
            gate = (1 << a) | (1 << b) | (1 << aux)
            put((a, b, aux), lambda x: not parity(x & gate))
            a = aux
        put((a,), lambda x: (x >> a & 1) == (row & 1))
    return tabs


def graph(tabs):
    rec = [(t, m, x) for t, tab in enumerate(tabs) for m, x in tab]
    edges = []
    for i, (a, ma, x) in enumerate(rec):
        for j in range(i):
            b, mb, y = rec[j]
            if a == b or (x ^ y) & ma & mb:
                edges.append((j, i))
    return rec, edges


def by_size(M, edges):
    neighbors = [0]*M
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i

    @lru_cache(None)
    def count(bits):
        if not bits:
            return (1,)
        i = max((j for j in range(M) if bits >> j & 1),
                key=lambda j: (neighbors[j] & bits).bit_count())
        b = bits ^ (1 << i)
        off, on = count(b), count(b & ~neighbors[i])
        out = list(off) + [0]
        for j, w in enumerate(on):
            out[j+1] += w
        while not out[-1]:
            out.pop()
        return tuple(out)
    return count((1 << M)-1)


def full_sets(tabs, edges):
    """Only for checks. Traverse independent transversals."""
    conflicts = defaultdict(set)
    for i, j in edges:
        conflicts[j].add(i)
    def rec(i, start, taken):
        if i == len(tabs):
            yield taken
            return
        for v in range(start, start+len(tabs[i])):
            if not taken & conflicts[v]:
                yield from rec(i+1, start+len(tabs[i]), taken | {v})
    return list(rec(0, 0, set()))


def tie(a, b, y):
    return {canon((s*a, s*b, -s*y)) for s in (1, -1)}


class Lift:
    def __init__(self, M, edges, T=None, priority=True):
        self.M = M
        self.T = T = 3*M if T is None else T
        deg = Counter(i for e in edges for i in e)
        self.ports = []
        self.rows = rows = set()
        self.E = E = len(edges)
        self.base = M*T+2*E
        self.n = 4*M*T+7*E
        n = 0
        for i in range(M):
            k = T+deg[i]
            assert k >= 2
            self.ports.append(tuple(n+1+3*h for h in range(k)))
            rows.update(tuple((n+abs(x))*sign(x) for x in c) for c in ring(k))
            n += 3*k
        self.rewards, self.joins = [], []
        nxt = [T]*M
        for i, j in edges:
            a, c = self.ports[i][nxt[i]], self.ports[j][nxt[j]]
            nxt[i] += 1
            nxt[j] += 1
            n += 1
            self.joins.append((i, j, a, c, n))
            rows.update(link_rows((a, a+1, n), (c, c+1, n)))
            if priority:
                rows.update(tie(a, a+1, n))
        for i, ports in enumerate(self.ports):
            assert nxt[i] == len(ports)
            for a in ports[:T]:
                n += 1
                self.rewards.append((i, a, n))
                rows.update(tie(a, a+1, n))
        assert n == self.n and len(rows) == 10*M*T+(24+2*int(priority))*E
        count = Counter(abs(x) for c in rows for x in c)
        assert len(count) == n and max(count.values()) <= 14
        assert all(len(scope(c)) == 3 and min(c) < 0 < max(c)
                   and tuple(-x for x in c) in rows for c in rows)

    def selected(self, x):
        return {i for i, (a, *rest) in enumerate(self.ports)
                if (x >> a ^ x >> (a+1)) & 1}

    def blocks(self, chosen):
        d = {}
        for i, ports in enumerate(self.ports):
            mode = int(i in chosen)
            for j, a in enumerate(ports):
                d[a] = [a, (-1)**mode*(a+1), ports[j-mode]+2]
        for i, j, a, c, y in self.joins:
            assert i not in chosen or j not in chosen
            d[c if i in chosen else a].append(y)
        for i, a, w in self.rewards:
            if i in chosen:
                d[w] = [w]
            else:
                d[a].append(w)
        assert len(d) == self.base+self.T*len(chosen)
        assert sorted(abs(x) for g in d.values() for x in g) == list(range(1, self.n+1))
        assert max(map(len, d.values())) <= 4
        # Check every signed clause on the whole switch product.
        links = {(x, -y) for g in d.values() for x in g for y in g if x != y}
        assert all(any((x, y) in links or (-x, -y) in links
                       for x, y in combinations(c, 2)) for c in self.rows)
        return list(d.values())


def word(groups, v):
    return 1 | sum(((v >> j & 1) ^ (x < 0)) << abs(x)
                   for j, g in enumerate(groups) for x in g)


def smallest():
    for prio in (True, False):
        lift = Lift(2, [(0, 1)], 1, prio)
        counts = Counter(tuple(sorted(lift.selected(x))) for x in range(1, 2 << 15, 2)
                         if not any(violates(x, c) for c in lift.rows))
        assert counts == {(): 16 if prio else 24, (0,): 32, (1,): 32}
        for taken in counts:
            groups = lift.blocks(set(taken))
            assert all(lift.selected(word(groups, v)) == set(taken)
                       for v in range(1 << len(groups)))
        print('enumerated', lift.n, prio, counts)


def old_words(n, src, rows):
    return {x for x in range(1, 2 << n, 2)
            if not any(violates(x, c) for c in src)
            and not any(parity(x & r) for r in rows)}


def decode(n, records, selected):
    bits = 1
    for i in selected:
        bits |= records[i][2]
    return bits & ((2 << n)-1)


def small_graphs():
    total = Counter()
    for n in (3, 4):
        src = [(1, -2, 3)] if n == 3 else [(1, -2, 3), (-1, 3, 4)]
        for rows in product(range(2 << n), repeat=2):
            tabs = tables(n, src, rows)
            rec, edges = graph(tabs)
            sets = full_sets(tabs, edges)
            words = old_words(n, src, rows)
            assert len(sets) == len(words)
            assert {decode(n, rec, s) for s in sets} == words
            total[len(sets)] += 1
    print('two active rows', sum(total.values()), sorted(total.items()))

def sample_hit(n, groups, width, rng):
    """Draw independent raw rows, then restrict to the given product. Check the raw history too.
    This is just a conditional control with the hidden partition revealed.
    """
    pivots = [g[0] for g in groups]
    assert all(a > 0 for a in pivots)
    d = len(pivots)
    base = word(groups, 0)
    # Bit-slice the first width rows. Generate the whole inactive tail
    # from the same bit source and ignore it.
    q = 1 << (n+1).bit_length()
    raw = [rng.getrandbits(q-1) for _ in range(n+1)]
    trunc = (1 << width)-1
    rhs = 0
    for j in range(n+1):
        if base >> j & 1:
            rhs ^= raw[j] & trunc
    columns = []
    for g in groups:
        col = 0
        for i in g:
            col ^= raw[abs(i)] & trunc
        columns.append(col)
    # Gaussian elimination in columns retaining the original coefficients.
    basis = {}
    for j, col in enumerate(columns):
        rep = 1 << j
        while col:
            top = col.bit_length()
            if top not in basis:
                basis[top] = col, rep
                break
            c, v = basis[top]
            col ^= c
            rep ^= v
    r = len(basis)
    v = 0
    while rhs:
        top = rhs.bit_length()
        if top not in basis:
            return r, None
        c, w = basis[top]
        rhs ^= c
        v ^= w
    assert v < 1 << d
    x = word(groups, v)
    test = 0
    for i in range(n+1):
        if x >> i & 1:
            test ^= raw[i]
    assert not test & trunc
    return r, x


def assert_schedule(M, N, D, W):
    # Charge the widths at this actual W, with exact dyadic probabilities.
    assert M < D and D+M <= N and (1 << D) <= W < (2 << D)
    total = charge = F()
    for j in range(D-M, D+M+1):
        s = abs(j-D)
        proposal = F(1 + int(s == 0), 8 << (s//2))
        total += proposal
        lam = F(W, 1 << j)
        charge += min(lam, 6/lam, 1)/proposal
    assert total <= 1 and charge < 240
    return float(charge)


def signed(body, rows, out):
    # Read each active source row in both polarities. The parser receives
    # the original trial and a recovered old word, without the graph.
    assert out is not None
    tail = list(rows)+[13]*(body.q-1-len(rows))
    calls = 0
    for mask in (0, 361):
        for z in range(2):
            h = body.history(len(rows), 5, tail, mask, z)
            bit = parity(body.field.tag(out >> 1, body.t) & mask) ^ z
            for b, trial in enumerate(public_rows(body, None, h)):
                y = body.complete(h, b, [out >> 1])
                assert verify(body, h, b, trial, y) == (b == bit)
                calls += 1
    return calls


def complete_cases():
    cases = [((1, 2, 3), (2, 4)), ((1, -2, 3), (15, 6, 12)),
             ((1, 2, 3), (6,)), ((1, 2, 3), (2, 4, 8))]
    rng = Random(5251)
    for c, rows in cases:
        n, src = 3, [c]
        body = HashBody(n, src)
        tabs = tables(n, src, rows)
        rec, edges = graph(tabs)
        K, M = len(tabs), len(rec)
        count = by_size(M, edges)
        lift = Lift(M, edges)
        ways = sum(v << (lift.base+i*lift.T) for i, v in enumerate(count))
        D = lift.base+K*lift.T
        words = old_words(n, src, rows)
        assert (count[K] if len(count) > K else 0) == len(words)
        assert not lift.selected(1) and not lift.selected((2 << lift.n)-1)
        for x in (1, (2 << lift.n)-1):
            assert not any(violates(x, c1) for c1 in lift.rows)
        print('source', c, rows, sorted(x >> 1 for x in words), K, M, len(edges),
              lift.n, len(lift.rows), D, count[-1], len(count)-1)
        if len(words) == 1:
            outside = ways-(1 << D)
            assert 0 < outside and (outside << (2*M)) < (1 << D)
            print('loss bits at least', D-outside.bit_length(), 'charge',
                  assert_schedule(M, lift.n, D, ways))

        for taken in full_sets(tabs, edges):
            groups = lift.blocks(taken)
            assert len(groups) == D
            witness = None
            obs = []
            for j in (D-5, D, D+1):
                rank, hit = sample_hit(lift.n, groups, j, rng)
                obs.append((j-D, D-rank, hit is not None))
                if hit is None:
                    continue
                assert not any(violates(hit, c1) for c1 in lift.rows)
                decoded = lift.selected(hit)
                assert decoded == taken
                witness = decode(n, rec, decoded)
                assert witness in words
            print('dominant group sizes', sorted(Counter(map(len, groups)).items()),
                  obs, 'verified requests', signed(body, rows, witness))


def exact_singletons():
    """Distribution of the entire 3-name outer law (7 words).
    Rank of the tag differences gives the forcing fraction, even when
    the bucket is too large to rely on the small-hull lemma.
    """
    src = [(1, 2, 3)]
    body = HashBody(3, src)
    initial = tuple(sorted(old_words(3, src, [])))
    law = Counter({initial: F(1)})
    forced, isolated = F(), F()
    q = body.q
    for j in range(q):
        cost = F(q-4, q*q)+(F(4, q) if j == 0 else 0)
        nxt = Counter()
        for words, mass in law.items():
            if words:
                tags = [body.field.tag(x >> 1, body.t) for x in words]
                span = {0}
                for t in tags[1:]:
                    span |= {x ^ t ^ tags[0] for x in span}
                forced += cost*mass/len(span)
                if len(words) == 1:
                    isolated += cost*mass
            for r in range(16):
                nxt[tuple(x for x in words if not parity(x & r))] += mass/16
        law = nxt
        assert sum(law.values()) == 1
    assert F(1, 192) <= isolated/forced < 1
    print('whole outer law', forced, isolated, float(isolated/forced))



def returned_columns():
    """Tiny lift. Exact signed moments for a reversible trial on the
    span of the actual tags. For each fixed bucket use two fresh
    fair bits and a table of output bits, with inverse by XOR.
    The table tests the clean implication; it sees the survivors.
    """
    from one_activation_body_for_all_hashes_and_parity_masks import Alphabet
    rng = Random(505)
    lift = Lift(2, [(0, 1)], 1)
    field = Alphabet(lift.n)
    t = lift.n.bit_length()**2-1
    all_x = [x for x in range(1, 2 << lift.n, 2)
             if not any(violates(x, c) for c in lift.rows)]
    needed = set(range(1, 6))
    observations = Counter()
    for _ in range(500):
        rows = [rng.getrandbits(16) for _ in range(5)]
        ys = tuple(x >> 1 for x in all_x if all(not parity(x & r) for r in rows))
        k = len(ys)
        if k not in needed:
            continue
        needed.remove(k)
        tags = [field.tag(x, t) for x in ys]
        labels = {0: ()}
        for x, tag in zip(ys, tags):
            labels.update({h ^ tag: sub+(x,) for h, sub in labels.items()})
        assert len(labels) == 1 << k
        for h, sub in labels.items():
            if len(sub) % 2:
                assert field.unpack(h, t) == list(sub)
                observations['verified odd tags'] += 1

        # z is the fair polarity. Initial |+> on it and on the two
        # coin bits. The answer is written by XOR, phased with z and
        # undone. The clean amplitude is the average of these 8 signs.
        N = 1 << k
        p = F(2, N)
        for trial in range(20):
            g = []
            for mask in range(N):
                restored = 0
                for z, coins in product(range(2), range(4)):
                    out = rng.getrandbits(1) if trial else ((mask & 1) ^ z)
                    for start in (0, 1):
                        wire = start ^ out
                        if not start:
                            restored += (-1)**(wire ^ z)
                        assert (wire ^ out) == start
                g.append(F(restored, 8))
            # The mask is uniform on all k signs, since the tags are
            # independent. Flexible masks cancel in the signed mean.
            score = (g[0]-g[-1])/N
            fourier = [sum(g[m]*(-1)**parity(m & z) for m in range(N))/N
                       for z in range(N)]
            odd = [v for i, v in enumerate(fourier) if parity(i)]
            assert sum(odd)*p == score
            clean = sum(x*x for x in odd)
            assert score**2 <= p*clean <= p
            observations['signed moments'] += 1
            observations['negative'] += int(score < 0)
            observations['strict'] += int(score**2 < p*clean)
            observations['dirty'] += int(sum(x*x for x in fourier) < 1)
            if not trial:
                assert clean == 1 and score == p
        if not needed:
            break
    assert not needed
    print('clean', sorted(observations.items()))


if __name__ == '__main__':
    smallest()
    small_graphs()
    complete_cases()
    exact_singletons()
    returned_columns()
