"""A missing optimal capped column can encode a clique on a perfectly passing native source."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from check_rational_partition_on_a_new_numbered_sat_packet import shuffled_print
from check_unconditioned_three_occurrence_native_sources import literal_score
from closure_pricing_on_capped_signed_sat_quartets import cyclic_sites, piece_value
from fractional_pieces_on_contaminated_numbered_sat_quotients import Packing
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from verify_received_fractional_quartet_partition import verified_rates


def two_anchor_table(n, edges, k, *, logarithmic=False):
    """Offer each edge and one nearly full clique, with an exact finite-menu dual."""
    if not 3 <= k <= n or any(not 0 <= u < v < n for u, v in edges):
        raise ValueError("expected a simple graph on n names and a target from 3 to n")
    size = k
    if logarithmic:
        level = (k+4)//3
        while True:
            size = 3*level-2
            added = size-k
            joined_edges = len(edges) + n*added + comb(added, 2)
            core_mass = 4*(joined_edges + comb(size, 2))-2
            if 2**level > core_mass:
                break
            level += 1
    joined = n + size-k
    anchors = (1, 2)
    masses = {(*anchors, 3+u, 3+v): 4 for u, v in edges}
    for v in range(n, joined):
        for u in range(v):
            masses[(*anchors, 3+u, 3+v)] = 4
    dummy = tuple(range(3+joined, 3+joined+size))
    for u, v in combinations(dummy, 2):
        masses[(*anchors, u, v)] = 4
    masses[(*anchors, *dummy[:2])] = 2
    incumbent = frozenset((*anchors, *dummy))
    value = piece_value(masses, incumbent)
    weights = {incumbent: Fraction(1)}
    dual = {anchors[0]: value}
    if logarithmic:
        filler = tuple(range(dummy[-1]+1, dummy[-1]+5))
        slack = 2**level - sum(masses.values())
        assert slack > 0 and slack % 2 == 0
        masses[filler] = slack
        weights[frozenset(filler)] = Fraction(1)
        dual[filler[0]] = slack
    menu = {frozenset(s): w for s, w in masses.items()}
    menu[incumbent] = value
    bound = sum(dual.values())
    return masses, menu, Packing(weights, bound, bound, dual), size+2


def numbered_balanced_stars(masses):
    """Place each marked tuple in two opposite signed stars at the actual cyclic addresses."""
    first = 1 + max(v for s in masses for v in s)
    pads = [(first+2*j, -(first+2*j+1)) for j in range(28)]
    frames = []
    for scope, weight in sorted(masses.items()):
        assert weight > 0 and weight % 2 == 0
        a, b, c, d = scope
        for _ in range(weight//2):
            for phase in (1, -1):
                left, right = divmod(len(frames) % 225, 15)
                pos, neg = pads[:14], pads[14:]
                pos.insert(left, (a, -b))
                neg.insert(right, (c, -d))
                signed = tuple(phase*v for pair in (*pos, *neg) for v in pair)
                frames.append((len(frames), signed))
    return ordinary_rows(frames)


def finite_graphs():
    n = 5
    universe = tuple(combinations(range(n), 2))
    classes = Counter()
    for mask in range(1 << len(universe)):
        edges = {s for j, s in enumerate(universe) if mask & (1 << j)}
        for k in (3, 4):
            masses, menu, packing, cap = two_anchor_table(n, edges, k)
            assert all(sum(packing.dual.get(v, 0) for v in s) >= w for s, w in menu.items())
            assert sum(menu[s]*w for s,w in packing.weights.items()) == packing.upper
            # Every positive-valued piece uses both anchors. Extra zero-price sites can fill its cap.
            vertices = range(3, 3+n+k)
            exact = max(piece_value(masses, frozenset((1, 2, *s))) for s in combinations(vertices, cap-2))
            present = any(set(combinations(s, 2)) <= edges for s in combinations(range(n), k))
            assert exact == packing.preserved + 2*present
            classes[k, present] += 1
    return sorted(classes.items())


def padded_and_native():
    output = []
    for closing in (False, True):
        edges = {(0, 1), (1, 2), (2, 3)}
        if closing:
            edges.add((0, 2))
        for logarithmic in (False, True):
            masses, menu, packing, cap = two_anchor_table(4, edges, 3, logarithmic=logarithmic)
            counts = {s: Counter({1: w}) for s, w in masses.items()}
            verified_rates(counts, menu, packing, cap, Fraction(1, 1024))
            pivots = sum(masses.values())
            if logarithmic:
                assert cap == 3*(pivots.bit_length()-1)
                # Join vertices accompany the original triple in a full-size candidate.
                joined_part = frozenset((1, 2, 3, 4, 5, *range(7, 7+cap-5)))
                assert len(joined_part) == cap
                gained = piece_value(masses, joined_part) - packing.dual[1]
                assert gained == (2 if closing else -2)
                output.append((closing, pivots, cap, packing.preserved, gained))
                continue
            rows = numbered_balanced_stars(masses)
            for decorated in (False, True):
                printed = shuffled_print(rows, decorated)
                src, actual_decorated = record_from_native(printed)
                stars, sites, observed = cyclic_sites(src)
                assert observed == counts
                positive = Counter(v for row in src.rows for v in row[1:] if v > 0)
                negative = Counter(-v for row in src.rows for v in row[1:] if v < 0)
                assert positive == negative
                mapping = {abs(v): abs(v) for row in printed for v in row}
                for exterior_bit in (0, 1):
                    word, loss = complete_literal_word(printed, src.rows, actual_decorated, mapping,
                                                       stars, dict.fromkeys(sites, exterior_bit))
                    assert word.keys() == mapping.keys() and literal_score(printed, word) == loss == 0
                output.append((closing, len(printed), cap, packing.preserved, (0, 0)))
    return output


if __name__ == "__main__":
    print("All five-vertex graphs, exact capped objective versus incumbent", finite_graphs(), flush=True)
    print("Physical constant-word scores and public logarithmic cap controls", padded_and_native(), flush=True)
