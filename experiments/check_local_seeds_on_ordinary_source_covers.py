"""Verify signed neighborhoods, correlated local outputs, and both literal lifts."""

from collections import Counter, deque
from fractions import Fraction as F
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_ordinary_clause_covers_at_five_row_junctions import check_cover, low_loss_word, scramble
from check_parity_scores_at_five_row_junctions import realize_source_word
from girth_in_the_truth_heat_bath_barrier import ball, incidence_girth
from local_seeds_on_ordinary_source_covers import (
    incidence, sign_by_conditional_expectation, signed_double_covers, sparse_scopes,
)
from ordinary_clause_covers_at_five_row_junctions import opposite_port_word, ordinary_cover, walk_return


def projection(v, sheets):
    return 1 + (v-1)//sheets


def rooted_ball(node, radius, graph, base_graph, sheets):
    patch = ball(graph, node, radius)
    reference = ball(base_graph, projection(node, sheets), radius)
    assert len(patch) == len(reference)
    assert {projection(v, sheets) for v in patch} == reference
    for v in patch:
        assert {projection(w, sheets) for w in graph[v] if w in patch} == reference.intersection(
            base_graph[projection(v, sheets)])
    return len(patch)


def eccentricity(graph, root):
    distance = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in distance:
                distance[v] = distance[u]+1
                queue.append(v)
    assert len(distance) == len(graph)-1
    return max(distance.values())


def local_xor(rows, graph, events, radius, sheets):
    """Joint failure mass for XORs of independent biased marks in overlapping balls."""
    targets = {}
    for index in events:
        for literal in rows[index]:
            v, bit = abs(literal), int(literal < 0)
            if v in targets and targets[v] != bit:
                return F(0)
            targets[v] = bit
    items = list(targets.items())
    inputs = [ball(graph, v, radius) for v, _ in items]
    total = F(0)
    for mask in range(1 << len(items)):
        odd = set()
        parity = 0
        for i, (_, bit) in enumerate(items):
            if mask >> i & 1:
                odd.symmetric_difference_update(inputs[i])
                parity ^= bit
        # Mark at base name j is one with probability (1+j mod 3)/8.
        coeff = prod(F(3 - projection(j, sheets) % 3, 4) for j in odd)
        total += (-1 if parity else 1) * coeff
    return total / (1 << len(items))


def rot(out, old):
    return ((3, -4), (4, 3))[out][old]


def phase_patch(rows, index):
    """One commuting signed clause phase and a 3/5,4/5 product rotation."""
    clause = rows[index]
    center = tuple(map(abs, clause))
    touching = [r for r in rows if any(abs(v) in center for v in r)]
    exterior = sorted({abs(v) for r in touching for v in r} - set(center))
    names = {v: i for i, v in enumerate((*center, *exterior))}
    masks = [(sum(1 << names[abs(v)] for v in r), sum(1 << names[-v] for v in r if v < 0))
             for r in touching]
    kernel = [prod(rot(v < 0, word >> i & 1) for i, v in enumerate(clause)) for word in range(8)]
    numerator = 0
    for y in range(1 << len(exterior)):
        subtotal = 0
        for x, weight in enumerate(kernel):
            word = 8*y+x
            parity = sum(word & mask == corner for mask, corner in masks) % 2
            subtotal += -weight if parity else weight
        numerator += subtotal**2
    return F(numerator, 2**len(names)*5**6)


def state_vector_check(rows):
    n, _ = incidence(rows)
    amps = []
    for word in range(1 << n):
        values = {v: word >> (v-1) & 1 for v in range(1, n+1)}
        amps.append((-1)**direct_loss(rows, values))
    for bit in range(n):
        stride = 1 << bit
        for block in range(0, 1 << n, 2*stride):
            for pos in range(block, block+stride):
                a, b = amps[pos], amps[pos+stride]
                amps[pos], amps[pos+stride] = 3*a-4*b, 4*a+3*b
    norm = sum(a*a for a in amps)
    assert norm == 2**n * 5**(2*n)
    for i, row in enumerate(rows):
        numerator = sum(a*a for x, a in enumerate(amps)
                        if all((x >> (abs(v)-1) & 1) == (v < 0) for v in row))
        assert F(numerator, norm) == phase_patch(rows, i)
    return len(rows)


def native_words(base, yes, no, no_word):
    total = 0
    for rows, bits in ((yes, opposite_port_word(yes)), (no, no_word)):
        word = sum(x << (v-1) for v, x in bits.items())
        assert len(rows) == 2*len(base)
        for dec in (False, True):
            total += realize_source_word(rows, word, dec)
    return total


def geometry(rng):
    totals = Counter()
    examples = []
    varied = set()
    for sites, degree, half_girth in ((31, 3, 2), (63, 3, 3), (127, 4, 4), (255, 4, 5)):
        scopes = sparse_scopes(sites, degree, half_girth)
        assert max(Counter(v for row in scopes for v in row).values()) <= degree
        signing = [tuple(v if rng.randrange(2) else -v for v in row) for row in scopes]
        base, yes, no, walks = signed_double_covers(signing)
        n, base_graph = incidence(base)
        girth = incidence_girth(n, base)
        assert girth > 2 * half_girth
        assert all(len(walk)*2 >= girth for walk in walks)
        height = eccentricity(base_graph, 1)
        assert height <= 2 * sites.bit_length() + 1
        examples.append((n, len(base), girth, height))
        samples = sorted(rng.sample(range(len(base)), min(8, len(base))))
        for planted, source in ((True, yes), (False, no)):
            rows = scramble(source, 2, rng)
            totals["ports"] += check_cover(rows, base, 2)
            _, graph = incidence(rows)
            for j, walk in enumerate(walks):
                assert walk_return(rows, 2, walk) == ((1, 0) if planted == (j == 0) else (0, 1))
                totals["returns"] += 1
            ecc = max(eccentricity(graph, root) for root in (1, 2))
            assert ecc <= 3*height+1
            witness = opposite_port_word(rows)
            if planted:
                assert direct_loss(rows, witness) == 0
            for f in range(len(rows)):
                totals["projected_nodes"] += rooted_ball(2*n+f+1, half_girth-1, graph, base_graph, 2)
            for f in samples:
                for r in range(half_girth-1):
                    base_mass = local_xor(base, base_graph, [f], r, 1)
                    for j in (0, 1):
                        assert local_xor(rows, graph, [2*f+j], r, 2) == base_mass
                        totals["private_laws"] += 1
                # Directly contract a non-Clifford proper-clause phase using its true outer spins.
                if girth >= 8 and degree <= 3:
                    expected = phase_patch(base, f)
                    varied.add(expected)
                    for j in (0, 1):
                        assert phase_patch(rows, 2*f+j) == expected
                        totals["quantum_laws"] += 1
            if half_girth >= 3:
                first = 2*n+1
                far = next(j for j in range(1, len(rows)) if 2*n+1+j not in ball(graph, first, 4))
                joint = local_xor(rows, graph, (0, far), 1, 2)
                assert joint == prod(local_xor(rows, graph, [f], 1, 2) for f in (0, far))
                totals["independent_pairs"] += 1
        no_word = {v: rng.randrange(2) for v in range(1, 2*n+1)}
        totals["sparse_native_rows"] += native_words(base, yes, no, no_word)
    assert len(varied) > 1
    return dict(totals), examples


def analytic_and_far_controls():
    d = 3072
    # 2^n times the one-word Chernoff risk <= exp(-n/8) (log 2 < 3/4).
    assert F(896, 1024) - F(3, 4) == F(1, 8) and 2 < sum(F(3, 4)**i / a for i, a in enumerate((1, 1, 2)))
    for length in range(2, 45):
        n = (2*d+1)**(2*length)+1
        assert (2*d+1)**length < n and 2*(2*d+1)**length <= n//8
        r = length-2
        b = 2*(d-1)
        colors = 1+3*(d-1)*(b**(r+1)-1)//(b-1)
        assert colors <= 2*b**(r+1) and colors**2 <= 4*n
    for s in range(512, 3000, 2):
        assert F(7*s, 64)-2-F(3*s, 32)-F(s, 256) >= F(s, 128)
    base, yes, no, walks = signed_double_covers(ordinary_cover(32, 1, False))
    old = low_loss_word(1)
    no_word = {2*v-1+j: bit for v, bit in old.items() for j in (0, 1)}
    assert direct_loss(no, no_word) == 1792
    assert [walk_return(yes, 2, w) for w in walks] == [(1, 0), (0, 1)]
    assert [walk_return(no, 2, w) for w in walks] == [(0, 1), (1, 0)]
    assert 256*(2*831) - 260 - 3*len(no) > 18*len(no)
    return native_words(base, yes, no, no_word)


def deterministic_signs():
    z = F(49, 57)
    mean = (7+z)/8
    assert 2*(mean**64/z**7)**14 < 1
    checked = 0
    for n in (7, 9, 11):
        scopes = sparse_scopes(n, 4, 2)
        rows = sign_by_conditional_expectation(scopes)
        hist = Counter()
        for x in range(1 << n):
            bits = {v: x >> (v-1) & 1 for v in range(1, n+1)}
            hist[direct_loss(rows, bits)] += 1
        assert sum(weight*z**v for v, weight in hist.items()) <= 2**n * mean**len(rows)
        checked += sum(hist.values())
    return checked


def main():
    rng = Random(15571)
    small = [(1, -2, 3), (-1, 4, -5), (3, 5, 6), (-4, 2, 7)]
    print("full-vector and patch quantum probabilities", state_vector_check(small), flush=True)
    counts, examples = geometry(rng)
    print("sites, signed clauses, incidence girth, base height", examples, flush=True)
    print("finite neighborhood and circuit controls", counts, flush=True)
    print("additional certified-gap native rows", analytic_and_far_controls(), flush=True)
    print("words in deterministic signing certificates", deterministic_signs(), flush=True)


if __name__ == "__main__":
    main()
