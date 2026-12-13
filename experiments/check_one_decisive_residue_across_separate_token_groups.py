"""Cyclic destination lists beside completely disconnected field groups."""
from collections import Counter
from itertools import combinations, product
from random import Random
from check_overlapping_partial_token_rows_on_both_marks import Ring, inputs
from crossed_charge_graphs_with_separate_token_pools import module, shift_name
from shared_demand_sites_in_two_cubic_charge_graphs import FrozenForest, holds
from signs_and_capacities_from_overlapping_token_lists import recover


def route(residues):
    """Solve incoming minus outgoing on a cycle at the wrong mark."""
    v = tuple(x % 15 for x in residues)
    if not v or not sum(v) % 15:
        return None
    spare = sum(v) % 15 - 1
    prev = 0
    out = []
    for i, t in enumerate(v):
        prev = (prev + (spare+1)*(i == 0) - t) % 15
        out.append(prev)
    assert out[-1] == 0
    return spare, out


class Groups(Ring):
    """One 3-torus and one 5-torus per pool, with no shared colors."""
    def __init__(self, bit, count=3, split=False, seed=30071, reverse=0):
        assert count >= 3
        self.k = bit
        self.sizes = [15]*count
        self.size = 15*count
        self.nsites = 30*count+13
        self.last = self.nsites+6
        self.sites = [tuple(range(43))]+[tuple(range(13+30*j, 43+30*j))
                                       for j in range(1, count)]
        self.rows, self.where = [], []
        self.owner = [None]+[0]*self.last
        for bits in product(range(2), repeat=3):
            if any(bits):
                self.put(0, tuple(-(3+i) if b else 3+i for i, b in enumerate(bits)))
        self.put(0, (-1, 2, 3))
        self.put(0, (1, -2, 3))
        self.put(0, (self.last if bit else -self.last, 3, 4))
        self.parts = {}
        for j, g in enumerate(self.sites):
            signals = [i+6 for i in g]+([] if j else [1, self.last])
            for q in (3, 5):
                p, raw, private = module(q, len(signals))
                names = dict(zip(p.source, signals, strict=True))
                names[3] = 3
                names.update((i, self.new((j, q))) for i in private)
                start = len(self.rows)
                for c in raw:
                    self.put((j, q), tuple(shift_name(names, i) for i in c))
                self.parts[j, q] = (p, names, private, start, len(self.rows))
        self.half = 32+4*self.size.bit_length()
        self.free = []
        for _ in range(5):
            bits = [self.new(0) for _ in range(4*self.half)]
            self.free.extend(bits)
            for i in range(len(bits)):
                self.put(0, (-3, 4, -bits[i ^ int(i >= 2*self.half)]))
        self.add_lists(Random(seed), split, self.half)
        assert 0 <= reverse < 1 << (count-1)
        self.reversed_sites = {i+6 for j in range(1, count)
                               if (reverse >> (j-1)) & 1 for i in self.sites[j]}
        # Reorient token links only. Every charge clause is literally fixed.
        for r in range(self.begin, len(self.rows)):
            row = self.rows[r]
            if any(abs(u) in self.reversed_sites for u in row):
                self.rows[r] = tuple(-u if abs(u) in self.reversed_sites else u for u in row)

    def decorate(self, beta, x, pos):
        word = super().decorate(beta, x, pos)
        for i in self.reversed_sites:
            word[i] ^= 1
        return word

    def deliver(self, residual):
        spare, f = route(residual)
        assert len(f) == len(self.sites)
        x, pos = [], {}
        for j, pool in enumerate(self.sites):
            plus = 15+f[j-1]-f[j]+spare*(j == 0)
            x.extend([1]*plus+[0]*(len(pool)-plus))
            for s in (0, 1):
                send = [a if s else 15-a for a in f]
                pred = (j-1) % len(f)
                names = [(pred, s, b) for b in range(send[pred])]
                names += [(j, s, b) for b in range(send[j], 15)]
                sites = [i for i in pool if x[i] == s]
                assert len(sites) == len(names)+(spare if s else 13-spare)*(j == 0)
                pos.update(zip(names, sites))
        assert len(pos) == 2*self.size == len(set(pos.values()))
        return x, pos

    def score(self, mark, x, pos):
        """Score every clause. No claimed defect omitted from scoring."""
        word = self.decorate(mark, x, pos)
        word.update(dict.fromkeys(self.free, 0))
        for (_, q), (p, names, private, _, _) in self.parts.items():
            controls = {j: word[names[j]] for j in p.source}
            flow, _ = FrozenForest(p).complete(p, q, controls)
            local = {}
            for v, edges in p.inc.items():
                values = [flow[e] for e in edges]
                a = p.view(q, v, controls.get(p.pin.get(v), 0), values)
                for key, value in a.items():
                    assert local.setdefault(key, value) == value
            word.update((names[i], local[i]) for i in private)
        assert len(word) == self.n
        return [i for i, c in enumerate(self.rows) if not holds(c, word)]


def physical(p):
    m = len(p.sites)
    assert p.score(p.k, *p.choices(p.size+13*p.k)) == []
    faults = []
    for j in range(m):
        for q in (3, 5):
            d = [0]*m
            d[j] = 15//q
            x, pos = p.deliver(d)
            misses = p.score(1-p.k, x, pos)
            assert [p.where[i] for i in misses] == [(j, q)]
            faults.extend(misses)
    for s in (0, 1):
        x, pos = p.choices(p.size+14-15*s, duplicate=s)
        i = p.exclusions[0, (0, s, 0), (0, s, 1)]
        assert p.score(1-p.k, x, pos) == [i]
        faults.append(i)
    print("signed, groups, variables, clauses, labels, isolated failures",
          p.k, m, p.n, len(p.rows), p.L, faults, flush=True)


def dot(r, x):
    return sum(i*j for i, j in zip(r, x, strict=True))


def subspaces(q):
    """All subspaces in dimension three, by dimension and annihilators."""
    all_values = tuple(product(range(q), repeat=3))
    lines = {}
    for v in all_values[1:]:
        line = frozenset(tuple(t*x % q for x in v) for t in range(q))
        lines[line] = v
    assert len(lines) == q*q+q+1
    yield frozenset({all_values[0]})
    yield from lines
    for v in lines.values():
        yield frozenset(x for x in all_values if dot(x, v) % q == 0)
    yield frozenset(all_values)


def census(p):
    """All three-coordinate residuals. Evaluate token clauses in parallel."""
    assert len(p.sites) == 3 and not p.reversed_sites
    bits = {}
    possible = []
    moves = {}
    for v in product(range(15), repeat=3):
        if sum(v) % 15 == 0:
            assert route(v) is None
            continue
        x, pos = p.deliver(v)
        sig = tuple((int(j == 0)+sum(x[i] for i in pool)) % 15
                    for j, pool in enumerate(p.sites))
        assert sig == v
        trial = 1 << len(possible)
        possible.append(v)
        for i, z in enumerate(x):
            if z:
                bits[6+i] = bits.get(6+i, 0) | trial
        for t, dest in pos.items():
            val = p.leaves[t][dest]
            bits[val] = bits.get(val, 0) | trial
    assert len(possible) == 3150
    all_ = (1 << len(possible))-1
    for t, seq in p.order.items():
        partial = bits.get(p.leaves[t][seq[0]], 0)
        for i, u in enumerate(p.prefixes[t], 1):
            partial |= bits.get(p.leaves[t][seq[i]], 0)
            bits[u] = partial
    for row in p.rows[p.begin:]:
        out = 0
        for j in row:
            out |= bits.get(abs(j), 0) ^ (all_ if j < 0 else 0)
        assert out == all_

    # Compute the modular test directly on every one of these placements.
    results = {}
    for q in (3, 5):
        mask = {}
        for row in product(range(q), repeat=3):
            hits = 0
            for j, x in enumerate(possible):
                if dot(row, x) % q == 0:
                    hits |= 1 << j
            mask[row] = hits
        for space in subspaces(q):
            hits = all_
            for row in space:
                hits &= mask[row]
            results[q, space] = hits
        moves[q] = mask
    counters = Counter()
    for a, b in product(subspaces(3), subspaces(5)):
        supported = results[3, a] & results[5, b]
        blocked = (1, 1, 1) in a and (1, 1, 1) in b
        assert blocked == (not supported)
        counters[blocked] += 1
    assert counters == {False:1744, True:48}
    sharp = []
    for row in product(range(15), repeat=3):
        if not (moves[3][tuple(v % 3 for v in row)] & moves[5][tuple(v % 5 for v in row)]):
            sharp.append(row)
    assert sharp == [(i, i, i) for i in (1, 2, 4, 7, 8, 11, 13, 14)]
    print("Routed vectors, literal token evaluations, span pairs, decisive single rows",
          len(possible), len(possible)*(len(p.rows)-p.begin), counters, sharp, flush=True)


def link_flips():
    """One common list of true labels. Only token clauses change."""
    from check_the_real_capacity_interval_on_both_token_injections import compressed
    from shared_integer_from_numbered_cubic_tables import Space
    from one_residue_direction_from_disconnected_groups_of_sites import join
    base = Groups(0)
    ids = tuple(2*i-1 for i in range(6, base.last))
    # Small projected equations granted for this comparison, verified on
    # the entire separate, untyped test below. No raw sign choices supplied.
    eq = {}
    for q in (3, 5):
        field = Space(q, ids)
        for j, pool in enumerate(base.sites):
            row = {(ids[i],): 1 for i in pool}
            row[()] = int(j == 0)
            field.add(row)
        eq[q] = field.on(ids)
    answers = set()
    for r in range(4):
        p = Groups(0, reverse=r)
        assert p.rows[:p.begin] == base.rows[:base.begin]
        assert not p.score(0, *p.choices(p.size))
        local = compressed(p.rows[:10]+p.rows[p.begin:], 1)
        proof = recover(local, ids, p.L)
        assert proof.support == tuple((u, int(i+6 not in p.reversed_sites))
                                      for i, u in enumerate(ids))
        assert join(proof, eq)[2] == []
        answers.add(proof.support)
    assert len(answers) == 4
    split = Groups(0, split=True)
    stats = {}
    assert recover(compressed(split.rows[:10]+split.rows[split.begin:], 1),
                   ids, split.L, stats) is None
    assert stats['islands'] == (43, 60)
    print("Fixed projected equations, different directions, split", len(answers), stats, flush=True)


def one_fill(p, mark, seed=53117):
    from check_overlapping_partial_token_rows_on_both_marks import projected_fields
    from one_residue_direction_from_disconnected_groups_of_sites import join
    from signed_directions_in_several_numbered_field_rows import propagate
    tables, ids, check = inputs(p, mark, seed)
    stats = {}
    proof = recover(tables, ids, p.L, stats)
    print("Signed overlap", len(tables), ids[:3], stats, flush=True)
    assert proof is not None
    eq = projected_fields(tables, ids, multiple=True)
    cost = {}
    assert propagate(eq, ids, cost) is None and cost['reason'] == 'disconnected'
    named, values, joint = join(proof, eq)
    print("Projection", cost, proof.bounds, named[3][1], named[5][1], values, joint, flush=True)
    assert bool(joint) == (mark == p.k)
    perm, classes = check
    inv = {x: i for i, x in enumerate(perm[:2*p.n])}
    old = []
    for a, b in classes:
        assert len(a) == len(b) == 31
        i, = [inv[u] for u in a if u in inv]
        j, = [inv[u] for u in b if u in inv]
        assert i ^ j == 1
        old.append((i//2+1, i%2))
    assert sorted(i for i, b in old) == list(range(6, p.last))
    orient = [b ^ int(i in p.reversed_sites) for i, b in old]
    reverse = 1-orient[0]
    expected = tuple((u, b ^ reverse) for u, b in zip(ids, orient, strict=True))
    assert proof.support == expected
    idx = {i-6: j for j, (i, _) in enumerate(old)}
    for side, row in enumerate(proof.rows):
        assert set(row) == {tuple(sorted((idx[i], perm[2*u-1]) for i, u in leaf.items()))
                            for (_, s, _), leaf in p.leaves.items() if s == side ^ reverse}
    for q in eq:
        assert len(eq[q]) == len(p.sites) and cost[q] == (len(p.sites),)*2
        total = p.nsites+mark+p.k if reverse else -mark-p.k
        assert named[q][1] == total % q
    assert joint == ([p.size+13*(p.k ^ reverse)] if mark == p.k else [])
    print("Trial, first raw site, record IDs, reversals", p.k, mark, old[0],
          sum(j not in inv for j in ids), sum(1-b for i, b in proof.support), flush=True)


def miniature():
    import numpy as np
    from check_prescribed_cubic_moments_from_written_matrix_rows import (
        small_layout, rows_of, syndrome, cube,
    )
    from one_residue_direction_from_disconnected_groups_of_sites import read
    m, _ = small_layout()
    rows = rows_of(m)
    answers = []
    for u, toggle in product(range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        log = {}
        b = read(rows, syndrome(rows, word), m.marker, m.t, log)
        assert b == word[m.marker] and log["miniature",][1-b]["reason"] == "binary"
        answers.append(b)
    print("Binary entrance", len(rows), m.t, answers, flush=True)


if __name__ == "__main__":
    miniature()
    census(Groups(0))
    link_flips()
    for b in (0, 1):
        p = Groups(b)
        physical(p)
        for mark in (0, 1):
            one_fill(p, mark)
    physical(Groups(1, 5, reverse=10))
