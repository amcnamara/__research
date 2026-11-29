"""Rank, affine-label and literal witnesses for the two genuine folded quartet partitions."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from balanced_pivot_degree_reduction import section_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_signed_closure_on_the_actual_regular_socket_lift import LeaveOneOut, reduced_log
from check_unconditioned_three_occurrence_native_sources import literal_score
from css_regular_recognition import linear_solve
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import SignedSockets


def type_entropy():
    largest = -1
    for i in range(5000):
        l, r = F(i, 10000), F(i+1, 10000)
        h = -r*reduced_log(r)[0]-(1-r)*reduced_log(1-r)[0]
        largest = max(largest, h+r-F(249, 200)*(1-(1-2*l)**4))
    assert largest < F(113, 100000)
    p = F(5*60, 2*DEGREE)
    assert 2*F(1, 10**7)*DEGREE/60*p/(1-p) < F(1, 10**6)
    z = F(2, 1000)
    h = -z*reduced_log(z)[0]-(1-z)*reduced_log(1-z)[0]
    assert h < F(22, 1000)*reduced_log(F(2))[0]
    assert p/(1-p)*DEGREE/60 < F(2501, 1000)
    return float(largest), float(h/reduced_log(F(2))[0]), float(p)


def affine_labels():
    rng = Random(56817)
    inequalities = conflicts = 0
    for n in range(2, 11):
        for _ in range(10):
            rows = [(i, rng.randrange(1, 1 << n)) for i in range(rng.randrange(1, 2*n))]
            basis = LeaveOneOut(rows)
            kernel = [w for w in range(1 << n) if all((m & w).bit_count() % 2 == 0 for _, m in rows)]
            # Reduce to quotient coordinates by processing every pivot, including those below a free bit.
            def signature(j):
                v = 1 << j
                for k in sorted(basis.basis, reverse=True):
                    if v >> k & 1:
                        v ^= basis.basis[k][0]
                return v
            labels = [signature(i) for i in range(n)]
            counts = Counter(labels)
            different = sum(v != w for v in labels for w in labels)
            minority = sum(min(w.bit_count(), n-w.bit_count()) for w in kernel)
            assert different*len(kernel) <= 4*n*minority
            assert (n-max(counts.values()))*n <= different
            inequalities += 2
            ref = rng.getrandbits(n)
            affine = [(g, ref >> j & 1) for j, g in enumerate(labels)]
            for i, a in enumerate(affine):
                for j, b in enumerate(affine[:i]):
                    if a == b:
                        assert all(((w ^ ref) >> i & 1) == ((w ^ ref) >> j & 1) for w in kernel)
                        conflicts += 1
    return inequalities, conflicts


def common_types():
    starts = {v: 1+64*(v-1) for v in range(1, 5)}
    pairs = [((1, -2), (3, 4)), ((1, -3), (2, -4))]
    prototypes = []
    for pos, neg in pairs:
        bank = [pos]+[pairs[0][0]]*14+[neg]+[pairs[0][1]]*14
        indices = []
        it = iter(range(4, 60))
        for j, row in enumerate(bank):
            indices.extend(abs(v)-1 if j in (0, 15) else next(it) for v in row)
        rows = section_rows(bank, indices, starts, 300)
        raw = tuple(v for _, i, j in rows for v in (i, j))
        prototypes.extend((raw, tuple(-v for v in raw)))
    types = sorted(map(abs, prototypes[0]))
    assert all(sorted(map(abs, frame)) == types for frame in prototypes)
    return prototypes, types


class FoldedLift:
    def __init__(self, seed):
        self.rng = Random(seed)
        self.frames, self.types = common_types()
        self.copies = 4*DEGREE
        self.pivots = self.copies*len(self.frames)
        self.clones = self.pivots//DEGREE
        self.names = len(self.types)*self.clones
        self.decks = {(t, sign): SignedSockets(self.clones, DEGREE)
                      for t in self.types for sign in (False, True)}
        self.offsets = {v: j*self.clones for j, v in enumerate(self.types)}
        self.queried = {}

    def slot(self, pivot, v):
        key = pivot, v
        if key not in self.queried:
            literal = self.frames[pivot//self.copies][v]
            self.queried[key] = self.offsets[abs(literal)]+self.decks[abs(literal), literal < 0].draw(self.rng)
        return self.queried[key]

    def equation(self, pivot, address):
        a, b = divmod(address, 15)
        slots = (2*a, 2*a+1, 30+2*b, 31+2*b)
        frame = self.frames[pivot//self.copies]
        return sum(1 << self.slot(pivot, j) for j in slots), 1 ^ (sum(frame[j] < 0 for j in slots) % 2)

    def native_star(self, pivot, cell):
        # Evaluate one selected local satisfying assignment at the old four truth tables.
        frame = self.frames[pivot//self.copies]
        tables = (0, 2, 4, 10)
        raw = {(1+self.slot(pivot, j)): (tables[(abs(v)-1)//64] >> cell) & 1
               for j, v in enumerate(frame)}
        p = self.names+1+pivot
        raw[p] = int(cell in (1, 2))
        lit = [(1+self.slot(pivot, j))*(-1 if v < 0 else 1) for j, v in enumerate(frame)]
        rows = [(p if j < 30 else -p, lit[j], lit[j+1]) for j in range(0, 60, 2)]
        assert literal_score(rows, raw) == 0
        clauses = 0
        for decorated in (False, True):
            _, _, blocks = print_native(rows, decorated)
            full = lift_named_word(rows, raw, decorated)
            actual = [r for block in blocks for r in block]
            assert literal_score(actual, full) == 0
            clauses += len(actual)
        return clauses


def first_dependency(equations):
    basis = {}
    seen = []
    for mask, rhs in equations:
        cert = 1 << len(seen)
        seen.append((mask, rhs))
        while mask:
            i = mask.bit_length()-1
            if i not in basis:
                basis[i] = (mask, rhs, cert)
                break
            a, b, c = basis[i]
            mask, rhs, cert = mask ^ a, rhs ^ b, cert ^ c
        if not mask and rhs:
            used = [eq for i, eq in enumerate(seen) if cert >> i & 1]
            a = b = 0
            for row, value in used:
                a ^= row
                b ^= value
            assert a == 0 and b == 1 and linear_solve(used) is None
            return len(seen), len(basis), len(used)
    raise AssertionError('the sampled system stayed consistent')


def original_degree():
    lift = FoldedLift(1851)
    rng = Random(4819)
    streams = []
    for all_pairs in (False, True):
        for _ in range(6):
            def draws():
                for _ in range(3*(lift.names+1)):
                    i = rng.randrange(lift.pivots)
                    address = rng.randrange(225) if all_pairs else i % 225
                    yield lift.equation(i, address)
            index, rank, support = first_dependency(draws())
            assert index <= 3*(rank+1)
            streams.append((all_pairs, index, rank, support))
    # Disjoint conflicting checks certify a positive finite lower bound for every full clone word.
    samples = rng.sample(range(lift.pivots), 12*3*(lift.names+1))
    independent = []
    for i in range(12):
        pivots = samples[i*3*(lift.names+1):(i+1)*3*(lift.names+1)]
        independent.append(first_dependency(lift.equation(j, j % 225) for j in pivots))
    clauses = sum(lift.native_star(samples[j], j % 4) for j in range(16))
    return lift.pivots, lift.names, streams, independent, clauses


if __name__ == '__main__':
    print('Entropy bound, rank price in bits and inclusion probability', type_entropy(), flush=True)
    print('Signature inequalities and directly forced affine bits', affine_labels(), flush=True)
    print('Original-degree folded-prefix certificates', original_degree())
