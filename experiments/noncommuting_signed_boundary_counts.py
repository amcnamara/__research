"""Opposite proper promises with the same planar edge-type counts and different cycle order."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_counted_boundaries_on_a_private_clause_cycle import common_rank, forbidden
from check_planar_cold_clause_partition import pair_rows
from counted_boundaries_on_a_private_clause_cycle import BITS, CountedClauseCycle, CyclePacket, polynomial_counts


def planar_core(side):
    if side < 3:
        raise ValueError("use a square grid of at least three faces per side")
    def vertex(i, j):
        return 1+i*(side+1)+j
    arcs = []
    for i in range(side):
        for j in range(side):
            if (i+j) % 2:
                continue
            face = (vertex(i, j), vertex(i, j+1), vertex(i+1, j+1), vertex(i+1, j))
            arcs.extend(zip(face, (*face[1:], face[0])))
    original = {v for edge in arcs for v in edge}
    extra = -(len(original)+2*len(arcs)-1) % 4
    fresh = max(original)+1
    expanded = []
    for index, (u, v) in enumerate(arcs):
        interior = 2+(extra if index == 0 else 0)
        path = [u, *range(fresh, fresh+interior), v]
        fresh += interior
        expanded.extend(zip(path, path[1:]))
    neighbors = {}
    for u, v in expanded:
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    assert all(len(ns) in (2, 4) for ns in neighbors.values())
    seen = {min(neighbors)}
    pending = deque(seen)
    marks = []
    while pending:
        u = pending.popleft()
        for v in neighbors[u]:
            if v not in seen:
                seen.add(v)
                pending.append(v)
                marks.append((u, v))
    assert seen == neighbors.keys() and len(marks) % 4 == 0
    core = tuple(row for j, (u, v) in enumerate(expanded) for row in pair_rows(u, v, (1, 0), fresh+j))
    return core, tuple(marks), len(original), extra


def ordered_packets(core, marks, grouped):
    order = tuple(range(len(marks)))
    if grouped:
        order = order[::2]+order[1::2]
    types = [(j % 2, 1-j%2) for j in range(len(marks))]
    return typed_cycle(core, marks, types, order), order


def typed_cycle(core, marks, types, order):
    k = len(marks)
    fresh = max(abs(v) for row in core for v in row)+1
    packets = []
    for i, j in enumerate(order):
        u, v = marks[j]
        a, c = types[j]
        left, right, helper = fresh+i, fresh+(i+1)%k, fresh+k+i
        rows = []
        for h, wanted in ((left, a), (right, c)):
            for x, y in product(BITS, repeat=2):
                rows.extend([forbidden((u, v, h), (x, y, 1-wanted))]*(1+(x ^ y)))
        rows.append((left, right, helper))
        packets.append(CyclePacket((u, v), left, right, (helper,), tuple(rows)))
    return CountedClauseCycle(core, packets)


def order_fixture(side, grouped):
    core, marks, v0, extra = planar_core(side)
    k = len(marks)
    law, order = ordered_packets(core, marks, grouped)
    assert not law.commuting and law.trace_witness is not None
    assert 3*k-len(core) == 3*v0+extra-3 >= 32
    assert len(law.clauses) == len(core)+13*k <= 16*(k-2)
    counts = Counter(abs(v) for row in law.clauses for v in row)
    assert max(counts.values()) <= 56 and len(counts) == 3*k+len(core)//2+1
    assert common_rank(core, tuple(f.packet for f in law.transfers)) == k
    return law, order, marks


def minimizing_word(law, order, marks, b):
    differences = {marks[j]: value for j, value in zip(order, b)}
    word = dict.fromkeys(law.core.variables, 0)
    for u, v in marks:
        word[v] = word[u] ^ differences[u, v]
    k = len(order)
    score = 0
    for i, f in enumerate(law.transfers):
        left, previous = order[i] % 2, 1-order[i-1]%2
        costs = [(1+b[i])*(x != left)+(1+b[i-1])*(x != previous) for x in BITS]
        score += min(costs)
        word[f.packet.left] = int(costs[1] < costs[0])
        word[f.packet.helpers[0]] = 1
    assert len(b) == k
    assert direct_loss(law.clauses, word) == direct_loss(law.core_rows, word)+score
    matrix = law.suffixes(word)[0]
    hist = dict(polynomial_counts(matrix[0]+matrix[3], law.digit))
    assert min(hist) == score and sum(hist.values()) == 1 << (2*k)
    return word, score, hist


def controls():
    results = []
    for side in (3, 4, 6):
        good, alternating, marks = order_fixture(side, False)
        bad, grouped, same_marks = order_fixture(side, True)
        assert same_marks == marks and good.core_rows == bad.core_rows
        assert good.types == bad.types and [set(g) for g in good.groups] == [set(g) for g in bad.groups]
        k, m = len(marks), len(good.clauses)
        target = [0]*k
        yes, y, _ = minimizing_word(good, alternating, marks, target)
        no, n, _ = minimizing_word(bad, grouped, marks, target)
        assert y == direct_loss(good.clauses, yes) == 0
        assert n == direct_loss(bad.clauses, no) == k-2
        assert 256*n-len(no) > 12*m
        interleaved = [i%2 for i in range(k)]
        clustered = ([0]*(k//4)+[1]*(k//4))*2
        def counts(bits):
            return Counter((j%2, b) for j, b in zip(grouped, bits))
        assert counts(clustered) == counts(interleaved)
        _, low, _ = minimizing_word(bad, grouped, marks, interleaved)
        _, high, _ = minimizing_word(bad, grouped, marks, clustered)
        assert high-low == k//2-2 and 256*(high-low)-2*k > 6*m
        # At an arbitrary positive activity each private link still has a genuine pair interaction.
        eta = F(2, 5)
        for transfer in (good.transfers[0], bad.transfers[-1]):
            for b in BITS:
                e = [sum(eta**d for d in transfer.costs[0, b, x, y]) for x, y in product(BITS, repeat=2)]
                assert e[0]*e[3]/(e[1]*e[2]) == (1+eta)/2
        try:
            bad.histogram()
        except ValueError as exc:
            assert "depends on cyclic order" in str(exc)
        else:
            raise AssertionError("a noncommuting cycle used the count-only contraction")
        results.append((side, k, m, n, 256*n-len(no), 256*(high-low)-2*k))
    return results


def literal_small():
    marks = tuple((i, i+1) for i in range(1, 5))
    core = tuple(r for i, edge in enumerate((*marks, (5, 1))) for r in pair_rows(*edge, (1, 0), 6+i))
    rng = Random(18231)
    total = draws = 0
    for grouped in BITS:
        law, _ = ordered_packets(core, marks, grouped)
        assert not law.commuting
        priv = [p.packet.left for p in law.transfers]+[p.packet.helpers[0] for p in law.transfers]
        residual = tuple(row for p in law.transfers for row in p.packet.rows)
        for bits in product(BITS, repeat=5):
            word = dict(zip(range(1, 6), bits)) | {v: rng.randrange(2) for v in range(6, 11)}
            exact = Counter(direct_loss(residual, word | dict(zip(priv, a))) for a in product(BITS, repeat=8))
            suffix = law.suffixes(word)[0]
            assert dict(polynomial_counts(suffix[0]+suffix[3], law.digit)) == dict(exact)
            cap = direct_loss(core, word)+min(exact)
            example = law.complete(word, F(1), cap, rng)
            assert word.items() <= example.items() and direct_loss(law.clauses, example) == cap
            total += sum(exact.values())
            draws += 1
    return total, draws


def compatible_centers():
    k = 8
    marks = tuple((i, i+1) for i in range(1, k+1))
    core = tuple(row for i, edge in enumerate((*marks, (k+1, 1)))
                 for row in pair_rows(*edge, (1, 0), k+2+i))
    types = [pair for pair in product(BITS, repeat=2) for _ in range(k//4)]
    tested = centers = 0
    summary = None
    rng = Random(50691)
    for target in product(BITS, repeat=k):
        links = list(zip(target, (*target[1:], target[0])))
        if target[0] or not target[-1] or Counter(links) != Counter(types):
            continue
        positions = {t: deque(j for j, p in enumerate(types) if t == p) for t in set(types)}
        order = [positions[t].popleft() for t in links]
        law = typed_cycle(core, marks, types, order)
        record = sorted((p, sorted(g)) for p, g in zip(law.types, law.groups))
        if summary is None:
            summary = record
        assert summary == record
        zero = dict.fromkeys(law.core.variables, 0)
        state_sites = [f.packet.left for f in law.transfers]
        helpers = [f.packet.helpers[0] for f in law.transfers]
        witness = zero | dict(zip(state_sites, target)) | dict.fromkeys(helpers, 1)
        assert direct_loss(law.clauses, witness) == 0
        x = {v: rng.randrange(2) for v in law.core.variables}
        for h in product(BITS, repeat=k):
            d = sum(a != b for a, b in zip(h, target))
            word = x | dict(zip(state_sites, h)) | dict.fromkeys(helpers, 1)
            native = direct_loss(law.clauses, word)-direct_loss(core, x)
            assert native >= 2*d
            counts = lambda s: sum(not (a or b) for a, b in zip(s, (*s[1:], s[0])))
            assert abs(counts(h)-counts(target)) <= 2*d
            tested += 1
        centers += 1
    assert centers == comb(k//2-1, k//4-1)**2
    return centers, tested


if __name__ == "__main__":
    print("Literal signed-cycle assignments and minimum-loss private completions", literal_small(), flush=True)
    print("Compatible named centers and private-state loss inequalities", compatible_centers(), flush=True)
    print("Grid side, marked rank, original clauses, NO minimum, certified global and clamped log gaps",
          controls(), flush=True)
