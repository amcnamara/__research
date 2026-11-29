"""Native words of one fair-start sweep, with no repeated measured mask."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from affine_heat_bath_on_received_signed_marks import AffineMarkBath, PENALTY
from check_distinct_mark_clique_sweeps_and_cut_bounds import edges_of
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from css_regular_recognition import linear_solve
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, rename_marks, row_marks
from one_signed_affine_sweep_on_switched_cliques import SwitchedCliques
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def trace_coefficients():
    p = [F(comb(14, j)*3**(14-j), 4**14) for j in range(15)]
    values = {(a, b): sum(z*w*min(i+a, j+b) for i, z in enumerate(p) for j, w in enumerate(p))
              for a, b in product((0, 1), repeat=2)}
    mu = F(405989817103029675, 144115188075855872)
    k = F(1564232384641751, 144115188075855872)
    count = 0
    for su0, su1, sv0, sv1, zu, zv in product((0, 1), repeat=6):
        value = F(0)
        for xu0, xv0 in product((0, 1), repeat=2):
            au, av = xu0^su0, xv0^sv0
            bu, bv = xu0^zu^su1, xv0^zv^sv1
            value += values[int(not (au or av)), int(not (bu or bv))]/4
        hu = (-1)**(su0^su1^zu)
        hv = (-1)**(sv0^sv1^zv)
        assert value == mu+k*(hu+hv+hu*hv)
        count += 1
    return count, mu, k


def fixture():
    model = SwitchedCliques(7, list(combinations(range(4), 2)))
    graph = nx.Graph()
    graph.add_edges_from(edges_of(model))
    ordered = list(nx.eulerian_circuit(graph, source=(0, 0)))
    center = (0, 6)
    incoming = next(e for e in ordered if e[1] == center and e[0][0] == 0)
    outgoing = next(e for e in ordered if e[0] == center and e[1][0] == 0)
    reversed_edges = {incoming, outgoing}
    n = len(graph)
    rng = Random(72521)
    bag = {v: i for i, v in enumerate(sorted(graph))}
    site = lambda v, j: 1+30*bag[v]+j
    plant = {i: rng.randrange(2) for i in range(1, 30*n+1)}
    rows, marks, half = [], {}, defaultdict(list)
    for i, (tail, head) in enumerate(ordered):
        pivot = 30*n+i+1
        plant[pivot] = 0
        pairs = [(site(tail, j), site(head, j)) for j in range(30)]
        frames = {}
        for endpoint in (tail, head):
            h = plant[site(endpoint, 0)]^plant[site(endpoint, 1)]^int(endpoint == head)
            h ^= int(endpoint == center and (tail, head) in reversed_edges)
            half[endpoint].append((-1)**h)
            frames[endpoint] = h
        s0 = rng.randrange(2)
        t0 = 1 ^ s0 ^ plant[pairs[0][0]] ^ plant[pairs[0][1]]
        tags = [(s0, t0), (s0^frames[tail], t0^frames[head])]
        marks[pivot] = tuple(tuple(sorted(pair)) for pair in pairs[:2])
        banks = [list(range(0, 30, 2)), list(range(1, 30, 2))]
        for bank, slot in zip(banks, divmod(i % 225, 15)):
            bank[0], bank[slot] = bank[slot], bank[0]
        for j in banks[0]+banks[1]:
            a, b = pairs[j]
            if j < 2:
                s, t = tags[j]
            else:
                s = rng.randrange(2)
                t = 1 ^ (j % 2) ^ s ^ plant[a] ^ plant[b]
                if j % 2 and tail[0] == head[0] == 0:
                    t ^= rng.randrange(2)
            rows.append((-pivot if j % 2 else pivot, -a if s else a, -b if t else b))
    assert all(sum(v) == 0 for v in half.values())
    assert literal_score(rows, plant) == 0
    assert row_marks(rows, compiled=True, designation=set(marks)) == marks
    checks = MarkedComparisons(rows, marks, set(marks))
    assert len({a for a, _ in checks.ordered}) == len(marks)
    assert linear_solve(checks.ordered) is None and sum(checks.profile(plant).values()) == 2
    assert checks.sampler.rank == 29*(n-1)
    return rows, marks


def native_checks():
    rows, marks = fixture()
    results = []
    for decorated in (False, True):
        rng = Random(84516+int(decorated))
        _, _, blocks = print_native(rows, decorated)
        printed, names = transformed([r for block in blocks for r in block], rng)
        labels = rename_marks(marks, names)
        source, recovered, mapping = recover_printed_junctions(printed)
        inverse = {abs(name): v for v, name in mapping.items()}
        local = rename_marks(labels, inverse)
        checks = MarkedComparisons(source, local, set(local))
        for penalty in (PENALTY, F(1, 8)):
            bath = AffineMarkBath.from_checks(checks, penalty)
            assert bath.rank == 27 and len(bath.counts) == 84
            passes = marked = joint = 0
            witnesses = []
            first_native = None
            for trial in range(512):
                x = rng.getrandbits(bath.n)
                draw = bath.step(x, rng)
                failed = bath.failures(draw.word)
                marked += 100000*failed <= 30967*len(marks)
                outside = {v: (draw.word >> j) & 1 for j, v in enumerate(checks.sampler.names)}
                original = optimal_word(checks.sampler.rows, outside)
                loss = literal_score(source, original)
                passes += 32*loss < 3*len(source)
                if first_native is None and 32*loss < 3*len(source):
                    full = _physical_word(printed, source, recovered, mapping, original, loss)
                    assert literal_score(printed, full) == loss
                    first_native = (trial+1, failed, loss)
                if 32*loss < 3*len(source) and 100000*failed <= 30967*len(marks):
                    joint += 1
                    if len(witnesses) < 2:
                        full = _physical_word(printed, source, recovered, mapping, original, loss)
                        assert set(full) == {abs(v) for clause in printed for v in clause}
                        assert literal_score(printed, full) == loss
                        witnesses.append((trial+1, failed, loss, draw.fresh_rank))
            assert passes and (penalty == PENALTY or len(witnesses) == 2)
            results.append((len(printed), str(penalty), passes, marked, joint, first_native, witnesses))
    return results


if __name__ == "__main__":
    print("Signed half-edge conditional means and exact coefficients", trace_coefficients(), flush=True)
    n = 4*3571321
    pop = 25508660227440
    _, mu, b = trace_coefficients()
    gap = F(45, 16) - (mu-b+2*b*F(6377166090568, pop)+4*b*F(2, pop))
    assert gap > F(8067, 10**7) and gap**2*n/58 > F(16, 100)
    assert 2**72 * F(11, 3571320)**12 < F(1, 2**140)
    print("Full-degree conditional native margin and tail exponent", float(gap), float(gap**2*n/58))
    print("Literal clauses, penalty, native/mark/joint hits and complete scored words", native_checks())
