"""Enumerate labelled incidences directly on the doubled-edge passive star."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import networkx as nx
from a_passive_star_at_a_six_contact_prism_marker import contacts, signed


def covers(rows, priority):
    # Group by the public local 3-by-3 squares and try every subset of three.
    # Cover each square once and each surviving third name once.
    slots = len(rows)//9
    hits = []
    codes = []
    for square in range(slots):
        labels = range(9*square, 9*square+9)
        assert all(a//3 == b//3 == square for a, b, _ in rows[labels.start:labels.stop])
        for choice in combinations(labels, 3):
            a, b, c = zip(*(rows[i] for i in choice))
            if all(len(set(t)) == 3 for t in (a, b, c)):
                hits.append((1 << square)+sum(1 << (slots+v) for v in c))
                codes.append(sum(1 << i for i in choice))
        assert len(codes) == 3*(square+1)

    def indices(mask):
        while mask:
            head = mask & -mask
            yield head.bit_length()-1
            mask ^= head
    choices = [0]*(4*slots)
    for i, c in enumerate(hits):
        for j in indices(c):
            choices[j] |= 1 << i
    assert all(c.bit_count() == 3 for c in choices)
    exits = []
    perturbed = []
    for i, c in enumerate(hits):
        kill = 0
        for j in indices(c):
            kill |= choices[j]
        exits.append(kill)
        todo = 0
        for e in indices(kill):
            todo |= hits[e]
        perturbed.append(todo)
    order = [i//9 for i in priority]

    def descend(names, labels, picked, todo):
        while names:
            if not todo:
                j = next((j for j in order if (names >> j) & 1), (names & -names).bit_length()-1)
                for i in indices(choices[j] & labels):
                    rest = names & ~hits[i]
                    yield from descend(rest, labels & ~exits[i], picked | codes[i], perturbed[i] & rest)
                return
            bit = todo & -todo
            todo ^= bit
            allowed = choices[bit.bit_length()-1] & labels
            if not allowed:
                return
            if allowed.bit_count() == 1:
                i = allowed.bit_length()-1
                picked |= codes[i]
                labels &= ~exits[i]
                names &= ~hits[i]
                todo = (todo | perturbed[i]) & names
        yield picked
    yield from descend((1 << len(choices))-1, (1 << len(codes))-1, 0, 0)


def margin():
    offset = F(1, 4)+F(1, 4096)
    z = F(13, 25)
    for r, sign in [(F(13, 200), 1), (F(73, 100), -1)]:
        scale = (1+r)**5
        one = (320+scale)/(320+65*scale)
        shifted = one-sign*offset
        # The sharper inherited heat bound also preserves the quoted
        # four-place physical thresholds before a sampler is charged.
        cutoff = F(7856 if sign == 1 else 2528, 10000)
        assert sign*(one-cutoff) > F(1, 2**217)
        assert sign*(shifted-z) > F(3, 200)
        print("r, XOR one, adversarial, surplus", r, one, float(shifted), float(sign*(shifted-z)))
    assert F(7776, 26035) > offset


def run():
    h = contacts(nx.MultiGraph([(0, 1), (0, 1)]), 0)
    n = h.n
    assert (n, len(h.triples)) == (102, 1836)

    def flag(v):
        return 9*(n+v)+2
    x, c = flag(4), flag(5)
    leaves = [flag(3*i+2) for i in range(7, 19, 2)]
    tail = [flag(3*i+2) for i in range(30, 34)]
    m = 9*(n+3)
    signs = [signed(h, b) for b in (False, True)]
    tripartite = []
    for col in zip(*h.triples):
        grouped = {}
        for i, u in enumerate(col, 1):
            grouped.setdefault(u, set()).add(i)
        tripartite.extend(map(frozenset, grouped.values()))
    for s in signs:
        assert Counter(map(frozenset, s.rows)) == Counter(tripartite)
        assert s.rows[0] == (m+1, m+2, m+3)
        assert s.program.advances(3)
    assert [s.program.marker for s in signs] == [4, 1]
    total = Counter()
    pieces = Counter()
    witness = {}
    wrong = 0
    for word in covers(h.triples, [x, c, *tail, *leaves]):
        def b(i):
            return (word >> i) & 1
        assert word.bit_count() == 612
        path, hub = b(x), b(c)
        assert not path*hub
        assert [b(flag(i)) for i in range(3)] == [path, 0, 0]
        assert all(b(flag(3*i+1)) == path for i in range(1, 7))
        assert all(b(flag(3*i+1)) == hub for i in range(7, 19))
        assert all(b(j) == b(j+27) for j in leaves)
        assert not any(b(flag(3*i+1)) for i in range(29, 34)) and not b(flag(3*29+2))
        suffix = tuple(map(b, tail))
        assert suffix == tuple(sorted(suffix))
        key = (path, hub, sum(suffix))
        mask = sum(b(j) << i for i, j in enumerate(leaves))
        # Condition just on the center and the first leaf. The low bit
        # certifies the center. A nonzero mask need not certify it.
        req = hub+2*(mask & 1)
        wrong += int(bool(path or req) != (path or hub))
        pieces[key, mask] += 1
        total[key] += 1
        assert (b(m), b(m+1), b(m+2)) == (1-path-hub, path+hub, 0)
        witness.setdefault((key, mask & 1), word)
    assert pieces == {((0, 1, 0), 0): 243, **{((0, 0, 0), t): 243 for t in range(64)},
                      **{((1, 0, j), t): 32 for j in range(5) for t in range(64)}}
    assert total.total() == 26035 and wrong == 7776 and len(witness) == 13
    print("incidence counts, full total, wrong mask", total, total.total(), wrong, flush=True)
    for ((path, hub, j), leaf), word in witness.items():
        for inv, s in enumerate(signs):
            full = s.lift(word)
            assert s.decode(full) == word
            assert ((full >> (s.program.marker-1) & 1) ^ inv) == path+hub
    print("complete split lifts", 2*len(witness))


if __name__ == "__main__":
    margin()
    run()
