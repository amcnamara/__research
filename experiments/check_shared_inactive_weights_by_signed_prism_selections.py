"""Unfold path lengths and all closed sets before grouping by residual deletion."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import networkx as nx

from check_vacancy_ratios_at_four_prism_orbits import paths
from one_inactive_distribution_at_five_closed_prism_contacts import FiveContacts, JointRatios, WIDTH


def ungrouped(g, seqs, perm):
    keys = []
    for start in (None, 0, 1, 2):
        for lengths in product(*(range(len(line)+1) for line in seqs)):
            if start is not None and lengths[start] != len(seqs[start]):
                continue
            if any(lengths[i] and start in (None, perm[i]) for i in range(3)):
                continue
            suffix = [x for line, k in zip(seqs, lengths) for x in line[len(line)-k:]]
            if suffix.count(None) > 1:
                continue
            blocked = frozenset(suffix)-{None}
            counts = [0, 0]
            for bits in product((0, 1), repeat=len(g)):
                if any(bits[u] for u in blocked) or any(bits[u] and bits[v] for u, v in g.edges()):
                    continue
                counts[bits[0]] += 1
            active = lengths[0] == len(seqs[0])
            assert counts[0] and (not counts[1]) == (0 in blocked)
            keys.append((start, lengths, active, blocked | {0}, *counts))
    return keys


seqs = ((0, 1, 2, 3, 4), (1,), (3, 0, 1))


def block(g):
    """Splice two positions from one new fixed triangle after X[0] and X[1]."""
    h = paths(g, seqs, (0, 2, 1))
    n = h.n
    sigma = list(h.sigma)+[n, None, None]
    for u, v in [(4, n+1), (7, n+2)]:
        sigma[v] = sigma[u]
        sigma[u] = 2*n+3-v
    return type(h).triangle_system(sigma)


def labelled(triples, j):
    """Select indexed triples meeting every original name exactly once."""
    import z3
    bits = [z3.Bool(f'pick{i}') for i in range(len(triples))]
    s = z3.Solver()
    for column in zip(*triples):
        groups = defaultdict(list)
        for x, b in zip(column, bits):
            groups[x].append(b)
        for group in groups.values():
            assert len(group) == 3
            s.add(z3.PbEq([(b, 1) for b in group], 1))
    hist = Counter()
    while True:
        result = s.check()
        if result == z3.unsat:
            return hist
        assert result == z3.sat
        m = s.model()
        indices = {i for i, b in enumerate(bits) if z3.is_true(m.eval(b))}
        assert len(indices)*3 == len(bits)
        assert all(len({triples[i][col] for i in indices}) == len(indices) for col in range(3))
        hist[(j in indices, j+1 in indices)] += 1
        s.add(z3.Or(*(z3.Not(bits[i]) for i in indices)))


def corners(g, groups, active, live):
    """Use only the prior single-vertex vacancy bounds. Expand every endpoint."""
    oracle = JointRatios({v: set(g[v]) for v in g})

    def interval(skip, drop):
        low = high = F(1)
        gone = set(skip)
        for v in sorted(drop):
            a, b = oracle.vacancy(v, gone)
            low *= a
            high *= b
            gone.add(v)
        return low, high
    boxes = []
    for d, n in groups.items():
        lower = upper = F(0)
        for other in active or (frozenset([0]),):
            common = d & other
            a, b = interval(common, other-common)
            c, e = interval(common, d-common)
            lower += a/e
            upper += b/c
        a, b = oracle.vacancy(0, set(d)-{0})
        fraction = F(live[d], n)
        odds = ((1/a-1)*fraction, (1/b-1)*fraction)
        boxes.append(tuple(product((n/upper, n/lower), odds)))
    values = []
    for vertex in product(*boxes):
        x = sum(w for w, q in vertex)
        y = int(bool(active))+sum(w*(1+q) for w, q in vertex)
        values.append(x/y)
    assert len(values) == 4**len(groups)
    print("corners, distinct, ends", len(values), len(set(values)), min(values), max(values))
    return min(values), max(values)


def check(zero):
    g = nx.wheel_graph(5)
    if zero:
        permutation = (0, 2, 1)
        h = block(g)
        lines = ((0, None, 1, None, 2, 3, 4),)+seqs[1:]
        target = (0, 31, 7)
    else:
        permutation = (1, 0, 2)
        h = paths(g, seqs, permutation)
        lines = seqs
        target = (4, 26, 3)
    keys = ungrouped(g, lines, permutation)
    active = [d for _, _, x, d, b, c in keys if x]
    groups = Counter(d for _, _, x, d, b, c in keys if not x)
    live = Counter(d for _, _, x, d, b, c in keys if not x and c)
    A = sum(b for _, _, x, d, b, c in keys if x)
    B = sum(b for _, _, x, d, b, c in keys if not x)
    C = sum(c for _, _, x, d, b, c in keys if not x)
    assert (A, B, C) == target
    assert all(c in (0, 1) for _, _, _, _, _, c in keys)  # 0 meets the entire rim
    # Independently calculate one weight per deletion and the occupied odds.
    grouped = Counter()
    for d, n in groups.items():
        free = set(g)-d
        choices = [set(x for i, x in enumerate(sorted(free)) if mask >> i & 1)
                   for mask in range(1 << len(free))]
        allowed = [t for t in choices if all(x not in t or y not in t for x, y in g.edges())]
        odds = F(sum(t.isdisjoint(g[0]) for t in allowed), len(allowed))
        grouped[0] += n*len(allowed)
        grouped[1] += n*len(allowed)*odds*F(live[d], n)
    assert (grouped[0], grouped[1]) == (B, C)
    j = 9*(h.n+3)
    hist = labelled(h.triples, j)
    assert hist == {(True, False): B, (False, True): A+C}
    print("labels, keys, A,B,C, probability", len(h.triples), len(keys), target, F(B, A+B+C))
    l, r = corners(g, groups, active, live)
    assert l <= F(B, A+B+C) <= r and r-l <= WIDTH
    for inv in (0, 1):
        obj = FiveContacts(h.triples, j+inv)
        assert obj.orbit == 0 and obj.contacts == set(g)
        assert obj.ratios.adj == {v: set(g[v]) for v in g}
        assert (obj.active, obj.vacant, obj.live) == (Counter(active), groups, live)
        assert obj.absence == (l, r)
        assert obj.interval == ((1-r, 1-l) if inv else (l, r))
    if zero:
        assert (groups[frozenset(g)], live[frozenset(g)]) == (6, 3)
        d = frozenset({0, 1, 3, 4})
        assert (groups[d], live[d]) == (3, 1)
    else:
        d = frozenset({0, 1})
        assert (groups[d], live[d]) == (3, 2)
        bad, = [b for _, _, x, t, b, c in keys if not x and t == d and not c]
        assert bad == 5 and F(B-bad, A+B-bad+C) == F(3, 4) < l
        wrong = sum(n for d, n in groups.items() if d in live)
        assert F(B, A+B+wrong) == F(13, 17) < l
        print("dropping the forced key, extending live odds to the whole group", F(3, 4), F(13, 17))


if __name__ == "__main__":
    check(False)
    check(True)
