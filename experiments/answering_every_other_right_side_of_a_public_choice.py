"""A fixed public source with one requested active right side.

The large finite check enumerates the address chart without expanding a
Tseitin circuit. The small check emits a proper ternary extension on 31 raw
names and uses the registered binary histories on those literal names.
"""

from collections import Counter, defaultdict
from types import SimpleNamespace

import numpy as np
from itertools import combinations, product

from reading_a_signed_cross_through_binary_hash_paths import (
    HashBody, binary_rank, center, old_words, parity, public_rows,
    read_source, source, verify,
)
from naming_a_multiparty_dnf_term_in_public_clause_activations import slot


class Chart:
    def __init__(self, k, program, witness, test):
        self.k = k
        self.m = (3**k).bit_length()
        self.M = 3**k + (1 << (self.m-1)) - 1
        self.h = program
        self.d = witness
        self.test = test
        self.region = (1 << self.m)-1
        self.spare = self.region + (1 << (program+witness))
        self.reserve = 1 << (self.m-1)
        self.cells = (self.h+1)*(self.d+1)
        assert 0 < program and 0 < witness and self.cells < self.m
        assert self.spare <= self.M < self.spare+self.reserve

    def rows(self, y):
        return [(y >> (i*(self.d+1))) & ((2 << self.d)-1) for i in range(self.h+1)]

    def guide(self, y):
        return int(y < self.reserve and any(v & 2 for v in self.rows(y)))

    def unprogrammed(self, rank):
        """Unprogrammed rows, witness payload, nominated source bit."""
        assert 0 <= rank < self.M
        if rank < self.region:
            return rank+1, 0, self.guide(rank+1)
        if rank >= self.spare:
            return self.reserve + rank-self.spare, 0, 0
        cell = rank - self.region
        u, w = divmod(cell, 1 << self.d)
        left = u | (int(not self.test(u, w)) << self.h)
        payload = 1 | (w << 1)
        y = sum(payload << (i*(self.d+1)) for i in range(self.h+1) if left >> i & 1)
        return y, payload, w & 1

    def activate(self, a, rank):
        y, payload, bit = self.unprogrammed(rank)
        for i in range(self.h):
            if a >> i & 1:
                y ^= payload << (i*(self.d+1))
        return y, bit

    def outside(self, a, y):
        assert 0 < y <= self.region
        result = [y-1]  # a regular answer even before checking the program
        if y & self.reserve:
            extra = y-self.reserve+self.spare
            if extra < self.M:
                result.append(extra)
        elif y < (1 << self.cells):
            rows = self.rows(y)
            active = {v for v in rows if v}
            if len(active) == 1:
                v, = active
                if v & 1:
                    u = a ^ sum((r & 1) << i for i, r in enumerate(rows[:-1]))
                    candidate = self.region + (u << self.d) + (v >> 1)
                    if self.activate(a, candidate)[0] == y:
                        result.append(candidate)
        return result


TINY = Chart(3, 1, 1, lambda u, w: u == w)
CORE = (4, 3, 173, 5, (0, 0, 0))


def word_bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def old(rank):
    # A fixed permutation of the rank intervals. The entire binary arm has
    # the reserve bit set so its four active output bits are raw binary bits.
    if 15 <= rank < 31:
        return center(*CORE[:3], rank-15, CORE[-1])
    t = rank+1 if rank < 15 else rank-15
    return center(*CORE[:4], (t//9, t//3 % 3, t % 3))


def source_word(rank):
    base = old(rank)
    letters = [i % 3 for i in range(9) if (base ^ CORE[2]) >> i & 1]
    g = 3*letters[0]+letters[1]
    Z = 1 << g
    same = int(not g and not letters[2])
    offset, payload, tap = TINY.unprogrammed(rank)
    D = offset ^ (Z & 31)
    T = payload ^ (Z & 3)
    return base | (Z << 13) | (same << 22) | (D << 23) | (T << 28) | (tap << 30)


def tiny_formula():
    """Inputs 1..13; nine letter-pair flags 14..22; default flag 23;
    D = 24..28; alternative partners T = 29..30; marked site 31.
    """
    clauses = set(source(*CORE))

    def add(*args):
        c = tuple(sorted(args, key=abs))
        assert len(set(map(abs, c))) == len(c)
        if len(c) == 3:
            clauses.add(c)
            return
        spare = next(i for i in range(1, 14) if i not in map(abs, c))
        add(*c, spare)
        add(*c, -spare)

    def conjunction(z, x, y):
        add(-x, -y, z)
        add(x, -z)
        add(y, -z)

    def letter(j, t):
        i = 3*j+t
        return -(i+1) if CORE[2] >> i & 1 else i+1

    for i, j in product(range(3), repeat=2):
        conjunction(14+3*i+j, letter(0, i), letter(1, j))
    conjunction(23, 14, letter(2, 0))

    # The default trit branch is rank 15+x. Its regular target is 16+x
    # and its payload and tap are zero. Here Z_0 is true.
    for i in range(4):
        lit = -(10+i) if i == 0 else 10+i
        add(-23, -(24+i), lit)
        add(-23, 24+i, -lit)
    for lit in (28, 29, -30, -31):
        add(-23, lit)
    for t in range(1, 27):
        rank = t-1 if t <= 15 else t+15
        value = source_word(rank)
        for i in range(24, 32):
            add(-(14+t//3), -letter(2, t % 3), i if value >> (i-1) & 1 else -i)
    return sorted(clauses)


def propagated(cnf, word):
    """Prove uniqueness using only the old 13 names and the full public CNF."""
    assignment = dict(enumerate(word_bits(word, 13), 1))
    while len(assignment) < 31:
        previous = len(assignment)
        for clause in cnf:
            if any(abs(i) in assignment and assignment[abs(i)] == (i > 0) for i in clause):
                continue
            left = [i for i in clause if abs(i) not in assignment]
            assert left
            if len(left) == 1:
                assignment[abs(left[0])] = int(left[0] > 0)
        assert len(assignment) > previous
    assert all(any(assignment[abs(i)] == (i > 0) for i in c) for c in cnf)
    return sum(v << (i-1) for i, v in assignment.items())


def physical_masks(a):
    # Every row tests two distinct raw coordinates. Z here is an already
    # computed flag, not an unobserved choice. A support change selects T.
    return tuple((1 << (23+i)) | (1 << ((28 if a and i < 2 else 13)+i)) for i in range(5))


def test_formula():
    cnf = tiny_formula()
    assert all(len(c) == len(set(map(abs, c))) == 3 for c in cnf)
    assert set(source(*CORE)) <= set(cnf)
    core = source(*CORE)
    actual = {w for w in range(8192)
              if all(any(((w >> (abs(i)-1)) & 1) ^ (i < 0) for i in c) for c in core)}
    assert actual == set(old_words(CORE)) == {old(rank) for rank in range(42)}
    for rank in range(42):
        w = propagated(cnf, old(rank))
        assert w == source_word(rank)
        for a in (0, 1):
            masks = physical_masks(a)
            assert binary_rank(masks) == 5
            assert len({b for mask in masks for b in range(31) if mask >> b & 1}) == 10
            assert (sum(parity(mask & w) << i for i, mask in enumerate(masks)), w >> 30) \
                == TINY.activate(a, rank)
    print("core", len(core), "proper source", len(cnf), "42 unique extensions, raw tap 31")
    return cnf


def crosscheck(chart):
    types = Counter()
    differences = Counter()
    for a in range(1 << chart.h):
        bins = defaultdict(list)
        for r in range(chart.M):
            y, bit = chart.activate(a, r)
            bins[y].append((r, bit))
        assert bins[0] == [(chart.region + (a << chart.d) + w, w & 1)
                           for w in range(1 << chart.d) if chart.test(a, w)]
        types[tuple(sorted({b for _, b in bins[0]}))] += 1
        double = Counter()
        for y in range(1, chart.region+1):
            rows = chart.outside(a, y)
            assert 1 <= len(rows) <= 2
            assert bins[y] == [(r, chart.guide(y)) for r in rows]
            double[chart.guide(y)] += len(rows)-1
        assert double.total() == chart.M-chart.region-len(bins[0])
        baseline = 1 << (chart.h+chart.d-1)
        remaining = chart.M-chart.spare
        true = Counter(b for _, b in bins[0])
        assert baseline + remaining - double[0] == true[0]
        assert baseline - double[1] == true[1]
        differences[double[0] - remaining - double[1]] += 1
    print("chart", chart.k, chart.m, chart.M, "nonzero answers checked",
          chart.region << chart.h, "zero types", sorted(types.items()),
          "signed differences", sorted(differences.items()))


def affine_cosets(bits):
    zero = frozenset({0})
    seen = {zero}
    todo = [zero]
    while todo:
        span = todo.pop()
        for x in range(1, 1 << bits):
            if x in span:
                continue
            larger = span.union(y ^ x for y in span)
            if larger not in seen:
                seen.add(larger)
                todo.append(larger)
    assert len(seen) == {5: 374, 6: 2825}[bits]
    return {frozenset(y ^ x for y in span) for span in seen for x in range(1 << bits)}


def restrictions():
    """All nonempty affine slices of the active 5-bit label and then of
    the same label with its marked bit. A missing word need not be certified
    dead in order to give an admissible reply."""
    zero = frozenset({0})
    cosets = affine_cosets(5)
    assert len(cosets) == 2451
    for a in (0, 1):
        for S in cosets-{zero}:
            y = min(S-zero)
            rank = y-1
            w = source_word(rank)
            value = sum(parity(mask & w) << i for i, mask in enumerate(physical_masks(a)))
            assert value == y and w >> 30 == TINY.guide(y)
    print("active affine subsets", len(cosets), "regular call covers", len(cosets)-1)

    def values(a):
        ans = defaultdict(list)
        for rank in range(TINY.M):
            w = source_word(rank)
            label = sum(parity(mask & w) << i for i, mask in enumerate(physical_masks(a)))
            ans[label | ((w >> 30) << 5)].append(w)
        return ans

    # Test actual restrictions against both distinct signed programs.
    programs = [values(a) for a in (0, 1)]
    for a, data in enumerate(programs):
        assert len(data) == 32
        degree = sum((-1)**(5 - (p & 31).bit_count()) * (p >> 5) for p in data)
        assert degree == -a  # top real multilinear coefficient
    graph = {y | (TINY.guide(y) << 5) for y in range(1, 32)}
    missing = {0, 32}
    bins = Counter()
    for S in affine_cosets(6):
        if S == missing:
            bins["exception"] += 1
            assert all(S.intersection(data) == {a << 5} for a, data in enumerate(programs))
            continue
        if S & graph:
            p = min(S & graph)
            assert all(source_word((p & 31)-1) in data[p] for data in programs)
            bins["regular"] += 1
        elif S & missing:
            p, = S & missing
            assert all(S.intersection(data) <= {p} for data in programs)
            bins["single possible label"] += 1
        else:
            assert all(not S.intersection(data) for data in programs)
            bins["absent"] += 1
            continue
        for mask in range(64):
            reply = parity(mask & p)
            for data in programs:
                actual = S.intersection(data)
                assert not actual or any(parity(mask & h) == reply for h in actual)
    assert bins["exception"] == 1
    print("marked affine subsets", bins.total(), sorted(bins.items()))


def numbered():
    cnf = test_formula()
    p = HashBody(31, cnf)
    tap = 1 << 31
    shape = SimpleNamespace(n=p.n, old=p.old, mark=p.mark)
    print("body", p.n, len(p.base), p.prefix)
    # The active numbered suffix is independent of all request bits.
    trial0 = public_rows(p, None, (0,)*p.prefix)
    assert set(cnf) == read_source(shape, trial0[0])
    common = trial0[0][p.mark:]
    assert common == trial0[1][p.mark:]
    # Read numbered identifiers back against the recovered signed rows.
    signed = sorted(p.base, key=lambda c: slot(p.n, c))
    assert all(j == p.n+slot(p.n, c) for c, (j, _, _) in zip(signed, common, strict=True))
    assert all(x[0] < y[0] for x, y in zip(common, common[1:]))
    addresses = np.array(signed, dtype=np.int32)
    signs = np.sign(addresses).astype(np.int16)
    cols = np.abs(addresses)-1
    off = np.array([(10*t+6*u) % 15 for _, t, u in common], dtype=np.int16)
    del signed, addresses, trial0

    def score(header, body, history, b, x):
        assert body is common
        assert len(x) == p.n and x[:p.mark] == (*history, b)
        assert header == tuple((i, v+1, v+1) for i, v in enumerate(x[:p.mark]))
        bits = np.asarray(x, dtype=np.int16)
        assert np.all((bits == 0) | (bits == 1))
        # The asserted header pays +/-1, every unpinned name has offset -4
        # and every disabled clause has the original nonzero default.
        shift = np.zeros_like(off)
        for i in range(3):
            shift += (bits[cols[:, i]]-2)*signs[:, i]
        return np.count_nonzero((shift+off) % 15 == 0)

    tests = Counter()
    certificates = 0
    complete = {}
    original_calls = 0
    inverse_masks = {physical_masks(a): a for a in (0, 1)}
    for a in (0, 1):
        for y in range(32):
            masks = physical_masks(a)
            rows = [(mask << 1) | (y >> i & 1) for i, mask in enumerate(masks)]
            ranks = TINY.outside(a, y) if y else [TINY.region + 2*a + a]
            observed = a if not y else TINY.guide(y)
            for z in (0, 1):
                history = p.history(5, 4, [*rows]+[0]*(p.q-6), tap, z)
                arms = [tuple((i, 1+v, 1+v) for i, v in enumerate((*history, b))) for b in range(2)]
                # A fresh print at the exceptional RHS checks prefix splicing.
                if y == 0:
                    fresh = public_rows(p, None, history)
                    assert all(arm == h+common for h, arm in zip(arms, fresh, strict=True))
                    del fresh
                assert tuple(t-1 for _, t, _ in arms[0][:-1]) == history
                pos = 2*p.width_bits
                raw = tuple(sum((arms[0][pos+i*32+j][1]-1) << j for j in range(32))
                            for i in range(5))
                assert raw == tuple(rows)
                received = inverse_masks[tuple(r >> 1 for r in raw)]
                address = sum((r & 1) << i for i, r in enumerate(raw))
                assert (received, address) == (a, y)
                if address:
                    assert TINY.outside(received, address) == ranks
                    assert TINY.guide(address) == observed
                assert history[p.start+31] == 1
                if not y:
                    complete[a, z] = history
                else:
                    # Numbered positions of the changed RHS, with zero-based indexing.
                    assert [i for i in range(p.prefix) if complete[a, z][i] != history[i]] == [
                        pos+i*32 for i in range(5) if y >> i & 1]
                for rank in ranks:
                    w = source_word(rank)
                    assert p.verified(w)
                    assert tuple(parity((2*w+1) & row) for row in rows) == (0,)*5
                    reply = z ^ observed
                    assert reply == z ^ parity(tap & p.field.tag(w, p.t))
                    for b in (0, 1):
                        x = p.complete(history, b, [w])
                        fails = score(arms[b], common, history, b, x)
                        assert (not fails) == (b == reply)
                        tests[b == reply, bool(y)] += 1
                        if not y and z == 0:
                            assert verify(p, history, b, arms[b]+common, x) == (not fails)
                            original_calls += 1
                    certificates += 1
    assert certificates == 168
    assert tests == {(good, side): 164 if side else 4
                     for good in (False, True) for side in (False, True)}
    print("128 paired histories, literal trial scores", sorted(tests.items()),
          "original verifier cross-checks", original_calls, "total active clause checks",
          2*certificates*len(p.base))


if __name__ == "__main__":
    crosscheck(TINY)
    crosscheck(Chart(4, 2, 1, lambda u, w: (u >> w) & 1))
    crosscheck(Chart(10, 4, 2, lambda u, w: (u >> w) & 1))
    restrictions()
    numbered()
