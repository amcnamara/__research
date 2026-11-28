"""Exercise clamped SAT words, dispersed XOR padding and a literal physical cycle."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

from check_physical_gate_graph import check_neighborhoods, holds
from check_physical_xor_parent_law import native_coefficient
from interior_selector_marginal import W, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, COLORS, DispersedRing, Group
from padded_xor_physical_completion import FixedClause, decode_clamped_body
from physical_xor_parent_law import DecodedGateBody, ParentStage
from sampler_cut_mixtures import mgg_edges


def fixture(old, edges, repeat, coupling, seed):
    rng = Random(seed)
    n = max(abs(v) for clause in old for v in clause)
    vertices = max((max(edge) for edge in edges), default=0)
    source = list(old)
    for i, (u, v) in enumerate(edges, vertices+1):
        for a, b in product(BITS, repeat=2):
            source.append((i if a ^ b else -i, -u if a else u, -v if b else v))
    raw = max(n, vertices)+len(edges)
    side = 1+isqrt(raw+len(source)-1)
    selectors = list(range(raw+1, raw+1+side**2))
    rng.shuffle(selectors)
    gates = [max(selectors)+i+1 for i in range(len(source))]
    rewards = [max(gates)+i+1 for i in range(len(selectors))]
    body = [(t, -x) for x, t in enumerate(selectors[:raw], 1)]
    body.extend(zip(selectors, (-r for r in rewards)))
    for t, g, (head, v, w) in zip(selectors[raw:], gates, source):
        for tv, value in product(BITS, repeat=2):
            wrong = 1-(tv & (value != (head > 0)))
            body.append(tuple(-i if val else i for i, val in zip((t, abs(head), g), (tv, value, wrong))))
        body.append((-g, v, w))
    for u, v in mgg_edges(side):
        body.extend([(-selectors[u], selectors[v]), (selectors[u], -selectors[v])] * coupling)
    body = body*repeat+[(selectors[-1],)]
    rename = [0, *rng.sample(range(1, max(rewards)+1), max(rewards))]

    def renamed(clause):
        return tuple(rename[v] if v > 0 else -rename[-v] for v in clause)

    rows = [renamed(rng.sample(clause, len(clause))) for clause in body]
    rng.shuffle(rows)
    return rows, [renamed(c) for c in old], rename[1:n+1], rename[n+1:vertices+1]


def printed_checks():
    old = [(1, 2, 2), (-1, 2, -3), (3, -2, -2), (1, -1, -1)]
    s = (len(old)+1).bit_length()
    internal = mgg_edges(s)
    pivot = Counter(v for e in internal for v in e).most_common(1)[0][0]
    edges = [(4+u, 4+v) for u, v in internal]+[(1, 4+pivot)]
    rng = Random(11281)
    checked = references = hosts = 0
    for es, repeat, coupling in (([], 2, 1), (edges, 1, 2), (edges, 2, 1)):
        rows, original, old_ids, new_ids = fixture(old, es, repeat, coupling, 1558+repeat+len(es))
        for old_bits in ((0, 0, 0), (1, 1, 1)):
            word = dict(zip(old_ids, old_bits))
            pins = {new_ids[-1]: 1} if new_ids and old_bits[0] else {}
            body = decode_clamped_body(rows, word, 3, len(rows)//3, pins, demand_step=0)
            stage, ring = body.stage, body.stage.base
            assert set(body.parent_ids) == set(old_ids+new_ids)
            assert {body.parent_ids[i]: h for i, h in stage.pins.items()} == word | pins
            assert ring.demand_after == len(rows)//3 and ring.demand_step == 0
            all_names = {abs(v) for row in rows for v in row}
            lam = F(2559, 2560)**repeat
            for b in BITS:
                factor = (2 if b else 1+lam)**(ring.n+len(stage.free))
                factor *= lam**((1-b)*(sum(old_bits)+sum(pins.values())))
                factor *= ((1+lam)**5 if b else (1+lam)**4*(1+lam**2))**len(es)
                for c in original:
                    first, tail = holds(c[:1], word), holds(c[1:], word)
                    # Independent enumeration of a single faulty gate and its tail.
                    factor *= sum(lam**(int(g != (b & (1-first)))+int(g and not tail)) for g in BITS)
                assert stage.reference(b) == factor*(5*W)**(len(rows)-1)*(3*W)
                references += 1
            for _ in range(12):
                bits = {v: rng.randrange(2) for v in all_names} | word | pins
                tau = tuple(bits[v] for v in body.selector_ids)
                h = tuple(bits[v] for v in body.parent_ids)
                work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
                local = [stage.parent_group(g, h).controls(tau, w) for g, w in enumerate(work)]
                assert [local[g][slot] for g, slot in ring.letters] == [holds(row, bits) for row in rows]
                assert body.named_draw(h, (tau, work, ())) == (bits, ())
                checked += len(rows)
            if es:
                size, d = check_neighborhoods(body, repeat, coupling)
                assert d == 9
                hosts += size
            else:
                for v, neighbors in enumerate(ring.ports):
                    zone = neighbors | {v}
                    ns = sum(i < ring.n for i in zone)
                    assert ns <= 13 and len(zone)-ns <= max(84*repeat, (32*coupling+44)*repeat+2)
                    assert stage.port(v) == neighbors
                hosts += len(ring.ports)
    return checked, references, hosts


def finite_body(fixed):
    # A single crossing copy and an old repeated-positive clause share their first parent.
    groups = [Group("copy", (0,)*5, tuple(product(BITS, repeat=5)), (0, 0)),
              FixedClause("clause", (0,), ((0,), (1,)), first=fixed, tail=fixed),
              Group("parent", (0,), ((),), (0,)), Group("parent", (0,), ((),), (0,)),
              Group("reward", (0,), ((0,), (1,))), Group("probe", (0,), ((),))]
    letters = [(g, s) for g, size in enumerate((21, 5, 1, 1, 1, 1)) for s in range(size)]
    adjoining = [(1, 4), (0, 5)]
    letters = [letter for letter in letters if letter not in adjoining]
    Random(677).shuffle(letters)
    letters[8:8] = adjoining
    ring = DispersedRing(1, groups, letters, 8, 2, F(2559, 2560), 0)
    reads = [(0, 1), (), (0,), (1,), (), ()]
    stage = ParentStage(ring, reads, 2, {0: fixed})
    return DecodedGateBody((1, 2), (3,), ((4, 5, 6, 7, 8), (9,), (), (), (10,), ()), stage)


def literal_rows(body):
    """Write the ten named variables' actual Boolean controls without using Group.controls."""
    rows = [(3, -4)]
    for gate, (a, b) in enumerate(product(BITS, repeat=2), 5):
        expected = a ^ b
        for tv, mismatch in product(BITS, repeat=2):
            assignment = (tv, expected ^ mismatch, 1-(tv & mismatch))
            rows.append(tuple(-v if bit else v for v, bit in zip((3, 4, gate), assignment)))
        rows.append((-gate, -1 if a else 1, -2 if b else 2))
    old = []
    for tv, false_head in product(BITS, repeat=2):
        assignment = (tv, 1-false_head, 1-(tv & false_head))
        old.append(tuple(-v if bit else v for v, bit in zip((3, 1, 9), assignment)))
    old.append((-9, 1, 1))
    groups = [rows, old, [(3, -1)], [(3, -2)], [(3, -10)], [(3,)]]
    return [groups[g][s] for g, s in body.stage.base.letters]


def finite_checks():
    rng = Random(51789)
    atoms = marks = draws = 0
    totals = []
    for fixed in BITS:
        body = finite_body(fixed)
        stage, ring = body.stage, body.stage.base
        rows = literal_rows(body)
        tables = {(g, probe, d): mul(private(g, probe), bridge(ring.spacer, d))
                  for g, probe, d in product(BITS, repeat=3)}
        sectors = [[0, 0], [0, 0]]
        for rest in product(BITS, repeat=9):
            bits = dict(enumerate((fixed, *rest), 1))
            matrices = [tables[holds(r, bits), len(r) == 1, j == ring.demand_after] for j, r in enumerate(rows)]
            sectors[bits[3]][bits[2]] += trace_chain(matrices)
            atoms += 1
        total = [sum(column) // 3**len(rows) for column in zip(*sectors)]
        assert sectors[1][0] != sectors[1][1]
        for h in BITS:
            child = ParentStage(ring, stage.reads, stage.count, {0: fixed, 1: h})
            assert child.count_interval(F(1, 4)) == (total[h],)*2
        assert stage.count_interval(F(1, 4)) == (sum(total),)*2
        totals.append(total)
        for b in BITS:
            scale = (W**(ring.spacer+1)-1)**len(rows)*stage.reference(b)
            for opened in ((), (8,), (2, 8)):
                support = frozenset(ring.n+j for j in opened)
                assert stage.activity(b, support)*scale == native_coefficient(stage, (b,), set(opened))
                marks += 1
        sampler = body.prepare_sampler()
        for _ in range(4):
            bits, colors = sampler(rng)
            assert bits[1] == fixed and set(bits) == set(range(1, 11))
            assert len(colors) == len(rows)*(ring.spacer+1) and set(colors) <= set(COLORS)
            draws += 1
    assert sum(totals[0]) != sum(totals[1])
    assert totals[0][1]*sum(totals[1]) != totals[1][1]*sum(totals[0])
    return atoms, marks, draws


def main():
    printed, refs, hosts = printed_checks()
    atoms, marks, draws = finite_checks()
    print(f"{printed} printed control comparisons, {refs} homogeneous references, {hosts} neighborhoods")
    print(f"{atoms} literal Boolean masses, {marks} marked coefficients, {draws} full conditional draws")


if __name__ == "__main__":
    main()
