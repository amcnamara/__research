"""Independent optimizer counts, physical insertion intervals and named sampler controls."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random
from types import SimpleNamespace

from balanced_native_witnesses_from_seven_windows import balanced_physical_layout
from check_xor_output_parity_path import small
from completing_balanced_physical_witnesses import (
    BalancedMaxima, GrowingParityStage, UniformMaximumCorrection, affine_chain, guard_choices,
    insertion_bounds, named_orientation, uniform_from_physical,
)
from depth_of_a_hidden_physical_sat_bit import sharp_site_strengths
from native_witness_weights_on_the_common_template import perfect_slot
from passive_packet_perfect_sample import weighted_index
from physical_bias_on_sparse_matching_chains import prepare_physical_draw
from sat_bit_from_ordered_neutral_cycles import GuardedCut


def slots_and_words():
    table = {key: len(words) for key, words in guard_choices().items()}
    local = 0
    for a, b, c, s in product(range(2), repeat=4):
        weights = [table[a, 1-s, d]*table[b, c, 1-d] for d in range(2)]
        total = perfect_slot(a, b, c, s, table)
        counted = 0
        for d, u, v in product(range(2), repeat=3):
            data = [(a, 1-s, d), (b, c, 1-d)]
            data.extend((1, u^i, v^j) for i, j in product(range(2), repeat=2))
            ways = prod(table[t] for t in data)
            if ways:
                assert Q(weights[d], 4*sum(weights)*ways) == Q(1, total)
            counted += ways
        assert counted == total
        local += counted
    rng = Random(5417)
    readouts = 0
    for formula, xs in (([], (0, 1)), ([(1,), (1,)], (1,)), ([(-1,), (1, -1)], (0,))):
        family = BalancedMaxima(1, formula)
        counts = Counter(abs(v) for row in family.ordered for v in row)
        cut = GuardedCut(family.ordered, Q(1, family.m), max(counts.values()))
        assert cut.source_names == list(range(1, family.old+1))
        for x in xs:
            for _ in range(2):
                bits = family.draw(x, rng)
                assert family.is_maximum(bits) and family.original_word(bits) == x
                assert cut.score(bytes([0])+bits) == 8*family.m+1
                for j in (0, 1, 2+family.data, 2+3*family.m-1, 2+4*family.m, family.width-1):
                    changed = bits[:j]+bytes((1-bits[j],))+bits[j+1:]
                    assert family.is_maximum(changed) == (
                        changed[:2] == bytes((1, 0)) and cut.score(bytes([0])+changed) == 8*family.m+1)
                    readouts += 1
    return local, readouts


def connected_witnesses():
    class Seeds:
        def __init__(self, seed):
            self.seed = seed

        def getrandbits(self, k):
            assert k == 1
            b = self.seed % 2
            self.seed //= 2
            return b

    checked = 0
    for k in range(1, 8):
        n, rows, draw = affine_chain(k)
        expected = {x for x in range(1 << n)
                    if all(any((x >> (abs(l)-1) & 1) == (l > 0) for l in row) for row in rows)}
        actual = Counter(draw(Seeds(h)) for h in range(1 << (k+1)))
        assert set(actual) == expected and set(actual.values()) == {1}
        checked += 1 << n
    return checked


def correction_laws():
    checked = calls = 0
    rng = Random(9182838)
    for n in range(1, 7):
        labels = tuple(bytes(w) for w in product(range(2), repeat=n))
        size = len(labels)
        for g in range(1, size+1):
            weights = {w: Q(1+(i % 3), 2) if i < g else Q(1, size**2*(i+1))
                       for i, w in enumerate(labels)}
            for h in {labels[0], labels[g-1]}:
                c = 16
                accepted = []
                reverse = []
                for i, x in enumerate(labels):
                    if i < g:
                        p = Q(1, 2*g)*weights[x]/(c*weights[h])
                        reverse.append(weights[x]*weights[h]/(c*weights[x]))
                    else:
                        p = Q(1, 2*size*g)*size*weights[x]/(c*weights[h])
                    accepted.append(p)
                assert len(set(reverse)) == 1
                assert all(p/sum(accepted) == w/sum(weights.values())
                           for p, w in zip(accepted, weights.values()))
                checked += size
            if n <= 3:
                def select(choices):
                    masses = [a*weights[x] for x, a in choices]
                    return lambda generator: choices[weighted_index(masses, generator)][0]
                maxima = SimpleNamespace(is_maximum=lambda x: x in labels[:g], original_word=lambda x: x)
                law = UniformMaximumCorrection(n, lambda gen: gen.choice(labels[:g]), maxima.is_maximum, 16)
                sample = law.prepare_label_sampler(select)
                reverse = uniform_from_physical(maxima, sample, select, 16)
                for _ in range(3):
                    assert sample(rng) in weights and reverse(rng) in labels[:g]
                    calls += 2
    return checked, calls


def vacancy_intervals():
    checks = 0
    for n in range(2, 7):
        ports = tuple(frozenset(w for w in range(n) if 0 < abs(w-v) <= 2) for v in range(n))
        rates = [Q(1+j%3, 4096) for j in range(n)]
        peak = max(rates[v]+sum(rates[i] for i in ns) for v, ns in enumerate(ports))
        def activity(c):
            return prod(rates[i] for i in c)*Q(1+(sum(c)+len(c)) % 5, 6)
        gas = SimpleNamespace(ports=ports, activity=activity)
        def weight(c):
            mass = Q(1)
            todo = set(c)
            while todo:
                component = {todo.pop()}
                front = component
                while front:
                    front = todo & set().union(*(ports[i] for i in front))
                    component = component | front
                    todo -= front
                mass *= activity(component)
            return mass
        def z(graph):
            return sum(weight(s) for j in range(len(graph)+1) for s in combinations(graph, j))
        for mask in range(1, 1 << n):
            graph = frozenset(i for i in range(n) if mask >> i & 1)
            for v in graph:
                exact = z(graph)/z(graph-{v})
                for width in (Q(1, 4), Q(1, 128), Q(1, 4096)):
                    lo, hi = insertion_bounds(gas, graph, v, width, peak)
                    assert 1 <= lo <= exact <= hi and hi-lo <= width
                    checks += 1
    return checks


def growing_degrees():
    budgets = []
    for retained in (1, 2, 4):
        for m in (48, 21840, 1 << 50, 1 << 900):
            b = sharp_site_strengths(retained, Q(1, m), 100)
            j, rep, a = b['coupling'], b['replication'], b['repeats']
            vertices = 200*a*(7+8*j)*100*m*rep
            xi = Q(1, 1 << (96*(retained+1)*(2*j//5-5)))
            kappa = Q(3, 1024**j-1)
            peak = 1204*xi + (8072*a+max(2016*a, (32*j+1010)*a+2))*kappa
            slope = 16*peak
            assert slope < Q(1, 2)
            tail = 2*slope/(1-slope)
            d = 0
            while 2*tail > Q(1, 64*vertices):
                d += 1
                tail *= slope
            budgets.append(d)
    return budgets


def native_draws_and_addresses():
    body, rows = small(2, {})
    @lru_cache(maxsize=2)
    def fixed(word):
        return GrowingParityStage(body.stage, {(0, 1): word[0]}, copies=2)
    rng = Random(73193)
    # The warm control has a singleton good set. Both actual masses are positive.
    mass = [fixed(bytes((i,))).exact_count() for i in range(2)]
    good = bytes((int(mass[1] > mass[0]),))
    law = UniformMaximumCorrection(1, lambda gen: good, lambda x: x == good, 8)
    sample = prepare_physical_draw(law, fixed, body)
    for _ in range(4):
        bits, colors = sample(rng)
        assert set(bits) == {abs(l) for row in rows for l in row}
        assert len(colors) == (body.stage.base.spacer+1)*len(rows) and set(colors) <= {0, 1, 2}
        output = (bits[4] ^ bits[9],)
        assert fixed(bytes(output)).targets[0] == output[0]
    layout, _ = balanced_physical_layout(1, [(1,)], 1)
    # Use nine real cycle roots from the enormous indexed path, with the original output names.
    selected = [layout.code.start[j] for j in (1, 2, 3, 4, 17, 82, 501, 3700, layout.code.cut.variables)]
    view = SimpleNamespace(code=SimpleNamespace(width=layout.code.width, start=[0, *selected]))
    bits, expected = {}, []
    for root in selected:
        word = []
        for j in range(24):
            copy = 24*root+j
            row = layout.ring.row(21*copy*layout.ring.repeats)
            assert len(row) == 2 and row[1] == -(layout.code.width+2+copy)
            b = rng.getrandbits(1)
            bits[-row[1]] = b
            word.append(b)
        expected.append(sum(word) % 2)
    assert named_orientation(view, bits) == bytes(expected)
    return 4, len(bits)


if __name__ == '__main__':
    print("Uniform guarded completions and full orientation perturbations", slots_and_words(), flush=True)
    print("Connected affine assignments", connected_witnesses(), flush=True)
    print("Accepted atom identities and bidirectional samples", correction_laws(), flush=True)
    print("Physical insertion enclosures", vacancy_intervals(), flush=True)
    print("Certified vacancy degrees at registered strengths", growing_degrees(), flush=True)
    print("Complete miniature draws and indexed native output addresses", native_draws_and_addresses(), flush=True)
