"""Check the full wildcard guard source, tiled physical coefficients and named draws."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_path_uniform_filter import guarded
from affine_physical_xor_path import sites
from compressing_native_right_extension_messages import reduce_equations
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_residual_character_expanders import graph_rows
from guarded_cycle_after_wildcard_cancellation import GuardedCellCycle
from helper_summed_affine_switch_walk import CollapsedLaw
from isolated_spacer_remainders import tile_shapes
from known_parent_xor_gas import BITS
from physical_wildcard_expander_path import WildcardPhysicalPath, recognize_wildcard
from reading_one_affine_path_syndrome import evidence, syndrome_word
from sampler_local_views import mgg_edges
from wildcard_guard_sources import WildcardSource, choices, wildcard_rows
from xor_output_parity_path import ParityPath, ParityStage


def state_values(source, w):
    return [sum(((w >> (v-1)) & 1) << j for j, v in enumerate(group)) for group in source.variables]


def check_sources(rng):
    counts = edges_checked = projected = 0
    for s in range(4, 65, 4):
        edges = {tuple(sorted(edge)) for edge in mgg_edges(s)}
        assert len(edges) == 4*s*s-6*s and (17*s*s+2*len(edges)) % 32 == 0
        edges_checked += len(edges)
    edges = [(0, 1), (2, 0), (1, 2)]
    for yes in BITS:
        rows = wildcard_rows(3, edges, yes)
        assert rows == tuple(graph_rows(3, edges, True, yes))
        for eps in (F(1, 3), F(1, 2**356)):
            law = CollapsedLaw(rows, eps, 1)
            totals = GuardedCellCycle(rows, eps, 1).masses()
            for y in BITS:
                size = 7*(2*len(rows)+1)
                order = rng.sample(range(size), size)
                src = WildcardSource(3, edges, yes, y, eps, 1, order)
                total = 0
                for w in range(512):
                    vals = state_values(src, w)
                    predicted = src.empty*prod(tab[v] for v, tab in zip(vals, src.tables))
                    if src.sparse:
                        predicted *= prod(F(law.factor(rows[j], w, y), 2) for j in src.connectors)
                    else:
                        predicted /= prod(map(sum, src.tables))
                    assert predicted == law.weight(w, y)
                    total += predicted
                    counts += 1
                assert total == totals[y]
                if src.sparse and eps < F(1, 16):
                    assert max(src.defect_rates) <= 7*(2*eps)**2 < F(1, 2**700)
                # A remote helper reaches two cells. Force projection and emission from the recovered labels.
                e = len(rows)-2
                physical = [order[7+14*e+j] for j in (0, 1, 2, 4, 5, 7, 11)]
                physical.append(order[0])
                ds = {0, 1} if src.sparse else set()
                projected_mass = Counter()
                for p, (blocks, helpers), word, residual in src.projected(physical, ds):
                    old = sum(src.bits(i, u) for i, u in blocks.items())
                    full = old | (y << 9) | sum(h << (10+j) for j, h in helpers.items())
                    logical = syndrome_word(src.guards, full)
                    wanted = sum(((logical >> src.logical[i]) & 1) << i for i in physical)
                    assert word == wanted and 0 < residual <= 1
                    projected_mass[word] += p
                    projected += 1
                assert sum(projected_mass.values()) == 1
                for _ in range(3):
                    _, (old, helpers), part, _ = next(src.projected(physical, ds, rng))
                    emitted = src.finish(old, helpers, rng)
                    assert emitted & sum(1 << i for i in physical) == part
                    canonical = sum(((emitted >> v) & 1) << j for j, v in enumerate(order))
                    assert all((a & canonical).bit_count() % 2 == r for a, r in evidence(src.guards))
    return counts, edges_checked, projected


def registered_codes(rng):
    n = 16
    edges = sorted({tuple(sorted(e)) for e in mgg_edges(4)})
    checked = 0
    for yes in BITS:
        rows = wildcard_rows(n, edges, yes)
        r = len(rows)//32
        guards = guarded(rows, 3*n, r)
        size = 7*len(guards)
        order = tuple(rng.sample(range(size), size))
        matrix = [(sum(1 << order[j] for j in sites(mask)), rhs) for mask, rhs in evidence(guards)]
        matrix.extend((a ^ b, x ^ y) for (a, x), (b, y) in zip(matrix[:32], matrix[1:33]))
        rng.shuffle(matrix)
        decoded = recognize_wildcard(order[::-1] if yes else order, reduce_equations(matrix))
        assert decoded == (n, edges, bool(yes), r, order)
        for _ in range(32):
            q = rng.getrandbits(3*n+1+len(rows))
            native = syndrome_word(guards, q)
            physical = sum(((native >> j) & 1) << u for j, u in enumerate(order))
            assert all((physical & a).bit_count() % 2 == x for a, x in matrix)
            checked += 1
    return size, checked


class ThreeEdgeSource:
    """Two old orientations per switch. Optionally favor zero at switch one."""
    def __init__(self, switch, weights, sparse):
        self.switch, self.weights, self.sparse = switch, weights, sparse
        self.defect_rates = [weights[1]/weights[0]] if sparse else []

    def word(self, old):
        return 1-self.switch | (old << 1) | ((old ^ self.switch) << 2)

    def dependencies(self, edge):
        return () if edge == 0 else (('cell', 0),)

    def projected(self, edges, defects, rng=None):
        mask = sum(1 << e for e in edges)
        if self.sparse:
            values = ((int(bool(defects)), F(1)),)
        elif mask & 6:
            values = choices(self.weights, rng)
        else:
            yield F(1), ({}, {}), self.word(0) & mask, F(1)
            return
        for old, p in values:
            yield p, ({0: old} if not self.sparse or defects else {}, {}), self.word(old) & mask, F(1)

    def finish(self, old, helpers, rng):
        if 0 in old or self.sparse:
            return self.word(old.get(0, 0))
        value, _ = choices(self.weights, rng)[0]
        return self.word(value)


def check_physical(rng):
    body, rows, chunks = scattered()
    local = ParityPath(body, ParityStage(body.stage, {}, 2))
    base = local.stage.base
    literal = literal_syndrome_masses(body, rows, chunks)
    scopes = local.stage.scopes[:3]
    fixed = [ParityStage(body.stage, {e: (w >> i) & 1 for i, e in enumerate(scopes)}, 2) for w in range(8)]

    def accepts(w, y):
        return ((y is None or 1-(w & 1) == y) and
                ((w >> 2) & 1) == (1-(w & 1) ^ ((w >> 1) & 1)))

    mass_checks = coefficients = draws = atoms = births = 0
    for rare in (False, True):
        odds = F(1, 2**18)
        def make(b, y):
            dummy = ThreeEdgeSource(y, (1, 1), False)
            weights = tuple(fixed[dummy.word(v)].reference(b)*(odds if rare and y and v else 1) for v in BITS)
            sparse = bool(rare and y)
            return ThreeEdgeSource(y, weights, sparse), weights[0] if sparse else sum(weights)

        def prior(w):
            return odds if rare and not (w & 1) and (w & 2) else F(1)

        path = WildcardPhysicalPath(local, make, accepts)
        expected = [sum(v*prior(w) for w, v in enumerate(literal) if accepts(w, y)) for y in BITS]
        for y, truth in [(None, sum(expected)), *enumerate(expected)]:
            lo, hi = path.count_interval(F(1, 10), y)
            assert lo <= truth <= hi <= F(11, 10)*lo
            mass_checks += 1
        for chart in path.charts:
            sparse, y, b = chart.source.sparse, chart.source.switch, chart.phase
            scalar = {w: fixed[w].reference(b)*prior(w) for w in range(8) if accepts(w, y)}
            for positions in ((0,), (23,), (0, 1), (13, 14, 15), (1, 17), (len(rows)-1, 0)):
                shape = tile_shapes(len(rows), set(positions))
                decomposed = 0
                for kinds in product(*[(0, 1) if k == 1 else (k,) for _, k in shape]):
                    selected = {chart.n+4*j+k for (j, _), k in zip(shape, kinds)}
                    for d in (BITS if sparse else (0,)):
                        c = frozenset(selected | ({chart.end} if d else set()))
                        weight = chart.activity(c)
                        assert 0 <= weight <= prod(chart.gas.rates[v] for v in c)
                        decomposed += weight*chart.reference
                        trial = chart.trial(c, rng)
                        assert trial is None or all(isinstance(values, dict) for values in trial)
                        births += 1
                native = frozenset(base.n+j for j in positions)
                assert decomposed == sum(v*fixed[w].activity(b, native) for w, v in scalar.items())
                coefficients += 1
        sample = path.prepare_sampler()
        for _ in range(3):
            bits, colors = sample(rng)
            tau = tuple(bits[v] for v in body.selector_ids)
            parents = tuple(bits[v] for v in body.parent_ids)
            work = tuple(tuple(bits[v] for v in names) for names in body.work_ids)
            emitted = sum((sum(work[g][0] for g in gs) % 2) << i for i, gs in enumerate(local.stage.edge_groups))
            assert accepts(emitted, None) and all(parents[v] == val for v, val in body.stage.pins.items())
            direct = literal_weight(rows, base, bits, colors)*prior(emitted)
            assert direct == local.stage.atom_weight(parents, (tau, work, colors))*prior(emitted)
            lo, hi = path.count_interval(F(1, 12))
            assert F(direct, hi) <= F(direct, sum(expected)) <= F(direct, lo)
            if not rare:
                scored = path.atom_probability(parents, (tau, work, colors), F(1, 12))
                assert scored == (F(direct, hi), F(direct, lo))
            draws += 1
            atoms += 1
    return mass_checks, coefficients, births, draws, atoms


if __name__ == '__main__':
    rng = Random(81293)
    print("old sector weights, simple remote edges, projected guard words:", *check_sources(rng), flush=True)
    print("literal masses, physical support sums, tiled births, full draws, atom checks:", *check_physical(rng), flush=True)
    print("registered physical coordinates and complete encoded words:", *registered_codes(rng))
