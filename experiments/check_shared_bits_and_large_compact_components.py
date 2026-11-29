"""Rectangle giants, shared seed prices and native bounded-bit draws on received component words."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from high_girth_tables_for_balanced_pivot_sources import lift_table, optimal_word, ordinary_rows, rectangle_error
from packing_extreme_pivot_profiles import H0
from rare_shared_bits_on_complete_component_words import RareWordLaw, draw_exterior, shared_flag_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents
from spreading_whole_compact_components import WholeComponentCover


def two_slot_error(counts):
    """Maximize over right subsets exactly after fixing a left subset."""
    n = len(counts)
    total = sum(map(sum, counts))
    worst = 0
    for mask in range(1 << n):
        signed = [sum(n*n*counts[i][j]-total for i in range(n) if mask >> i & 1) for j in range(n)]
        worst = max(worst, sum(z for z in signed if z > 0), -sum(z for z in signed if z < 0))
    return Q(worst, total*n*n)


def giant_checks():
    tested = positive = split = 0
    for n in (2, 3):
        for mask in range(1, 1 << (n*n)):
            counts = [[(mask >> (n*i+j)) & 1 for j in range(n)] for i in range(n)]
            pairs = [(i, j) for i,j in product(range(n), repeat=2) if counts[i][j]]
            delta = two_slot_error(counts)
            assert delta == rectangle_error(pairs, n)
            tested += (1 << n)**2
    for n in (3, 4):
        for mask in range(1, 1 << (n*n)):
            counts = [[(mask >> (n*i+j)) & 1 for j in range(n)] for i in range(n)]
            delta = two_slot_error(counts)
            if delta >= Q(2, 9):
                continue
            graph = nx.Graph()
            graph.add_nodes_from(range(2*n))
            graph.add_edges_from((i, n+j) for i,j in product(range(n), repeat=2) if counts[i][j])
            parts = list(nx.connected_components(graph))
            giant = max(parts, key=lambda c: sum(v < n for v in c))
            total = graph.number_of_edges()
            for fraction in (Q(sum(v < n for v in giant), n), Q(sum(v >= n for v in giant), n),
                             Q(graph.subgraph(giant).number_of_edges(), total)):
                assert fraction > Q(2, 3) and fraction*(1-fraction) <= delta
            positive += 1
            split += len(parts) > 1
    # Use equal left and right uniform marginals and complete products within each piece.
    for a, b in ((1, 3), (1, 4), (2, 5), (1, 7)):
        n = a+b
        counts = [[b if i < a and j < a else a if i >= a and j >= a else 0
                   for j in range(n)] for i in range(n)]
        assert two_slot_error(counts) == Q(a*b, n*n)
    assert two_slot_error([[int(i == j) for i in range(3)] for j in range(3)]) == Q(2, 9)
    return tested, positive, split, 4


def coins():
    cells = draws = sublevels = 0
    rng = Random(9603)
    for maximum in range(1, 16):
        for number in (1, 2, 3, 17, 1025):
            law = RareWordLaw(maximum, number)
            d = 1 << maximum
            for bits in range(maximum+1):
                q = 1 << bits
                common, rare, total = law.masses(bits)
                for ref in (0, q-1):
                    for w in range(q):
                        a = total-(q-1)*rare if w == ref else rare
                        b = total-(q-1)*common if w == ref else common
                        assert a+(d-1)*b == d*total//q and min(a,b) >= 0
                        cells += 1
                assert 2*number*(q-1)*rare <= total
                if maximum <= 3 and number <= 3:
                    for flag, width in enumerate((common, rare)):
                        got = Counter(law.value(bits, q-1, flag, j) for j in range(total))
                        assert all(got[x] == (total-(q-1)*width if x == q-1 else width) for x in range(q))
                        draws += total
                law.value(bits, rng.randrange(q), 1, rng.getrandbits(law.private_bits))
    sizes = (4, 8, 16)
    chosen = (2, 5, 14)
    mass = Q(1, 16)
    atoms = {}
    for x in product(*(range(s) for s in sizes)):
        common = prod((Q(1,s)-mass*int(v == w))/(1-mass) for s,v,w in zip(sizes, x, chosen))
        atoms[x] = mass*int(x == chosen)+(1-mass)*common
    assert sum(atoms.values()) == 1 and atoms[chosen] == mass
    for i, size in enumerate(sizes):
        assert all(sum(p for x,p in atoms.items() if x[i] == w) == Q(1,size) for w in range(size))
    # Every cardinality's highest-mass event verifies the arbitrary shared-label inequality.
    cumulative = 0
    for count, p in enumerate(sorted(atoms.values(), reverse=True), start=1):
        cumulative += p
        u = Q(count, prod(sizes))
        limit = sum(min(weight, u/weight**(len(sizes)-1)) for weight in (mass, 1-mass))
        assert cumulative <= limit and (cumulative/2)**len(sizes) <= u
        sublevels += 1
    return cells, draws, sublevels, atoms[chosen]


def paired_slot_table():
    n = 61
    steps = (1, 2, 4, 8, 16, 32)
    # An exact trace bound on the nonconstant singular values of the circulant shift matrix.
    closed = [1]+[0]*(n-1)
    for _ in range(6):
        new = [0]*n
        for a,b in product(steps, repeat=2):
            for j, weight in enumerate(closed):
                new[(j+a-b) % n] += weight
        closed = new
    excess = Q(n*closed[0], len(steps)**12)-1
    assert excess < Q(3,4)**12
    table = [[tuple((t+s*j) % n for j in range(60)) for s,t in product(steps, range(n))]]
    star = tuple(-v if v % 2 else v for v in range(1, 61))
    rows = ordinary_rows(lift_table([star], table, n))
    source = ExteriorComponents(rows)
    assert len(rows) == 10980 and len(source.sites) == 30
    assert all(len(c) == 122 for c in source.sites.values())
    assert all(len(rr) == 366 for rr in source.by_component.values())
    assert all(len(set(t)) == 60 for t in table[0])
    cover = WholeComponentCover(source, 3, Random(901))
    before = Counter((a,b) for _,a,b in cover.print_rows())
    for p,c,_ in cover.slots[::641]:
        cover._swap(p, c, 0, 2)
    lifted = cover.print_rows()
    after = ExteriorComponents(lifted)
    assert Counter((a,b) for _,a,b in lifted) == before
    assert len(after.sites) == 90 and all(len(c) == 122 for c in after.sites.values())
    return rows, excess, len(lifted)


def printed():
    rows, excess, lifted = paired_slot_table()
    rng = Random(7433)
    evidence = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        hidden, _ = transformed([r for block in blocks for r in block], rng)
        recovered, style, mapping = recover_printed_junctions(hidden)
        model = ExteriorComponents(recovered)
        sites = {v for part in model.sites.values() for v in part}
        ref = named_two_sat(sites, [r[1:] for r in model.rows])
        assert ref is not None
        forced = []
        for flag in (0, 1):
            full = optimal_word(model.rows, draw_exterior(model, ref, flag, rng))
            loss = literal_score(model.rows, full)
            actual = _physical_word(hidden, recovered, style, mapping, full, loss)
            assert literal_score(hidden, actual) == loss
            forced.append(loss)
        assert forced[1] == 0
        full, flag = shared_flag_word(recovered, ref, rng)
        ordinary = literal_score(model.rows, full)
        assert not flag and ordinary >= 0
        evidence.append((len(hidden), tuple(forced), ordinary))
    return excess, lifted, evidence


if __name__ == "__main__":
    print("boxes, certified simple supports, split simple supports, sharp split weighted tables", giant_checks(), flush=True)
    print("exact conditional masses, private tickets and shared-label sublevels", coins(), flush=True)
    assert H0-Q(3,32)-21*Q(1,2**25)/4 > Q(3,20000)
    print("six-step nonconstant trace and hidden native words", printed(), flush=True)
