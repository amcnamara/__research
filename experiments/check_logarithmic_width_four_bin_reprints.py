"""Literal truth-bin, named-fiber and microscopic checks for the merged reprint."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from check_winding_at_signed_five_row_junctions import conditional_atom
from merging_coordinates_of_the_loss_frequency_span import MergedProfilePrint, mergeable_pair
from reprinting_ordinary_loss_at_binary_rank import ColoredProfilePrint, OrdinaryRankPrint
from winding_at_signed_five_row_junctions import COLD


def corner(scope, forbidden):
    return tuple(-v if forbidden >> i & 1 else v for i,v in enumerate(scope))


def parity_rows(scope, forbidden_parity=1):
    return [corner(scope, c) for c in range(8) if c.bit_count() % 2 == forbidden_parity]


def profile(rows, word):
    counts = [0]*4
    for row in rows:
        truths = sum(((word >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in row)
        counts[truths] += 1
    return tuple(counts)


def loss_directions(truths):
    # Transform a complete literal loss table; independent of symbolic collection.
    coefficients = [counts[0] for counts in truths]
    step = 1
    while step < len(coefficients):
        for start in range(0, len(coefficients), 2*step):
            for j in range(start, start+step):
                a, b = coefficients[j], coefficients[j+step]
                coefficients[j], coefficients[j+step] = a+b, a-b
        step *= 2
    return {i for i,c in enumerate(coefficients) if i and c}


def linear_span(directions):
    span = {0}
    for x in sorted(directions):
        if x not in span:
            span |= {y ^ x for y in tuple(span)}
    return span


def permitted_pairs(directions, width):
    span = linear_span(directions)
    return {(a,b) for a,b in combinations(range(width), 2)
            if (1 << a | 1 << b) not in span
            and all(not (h >> a & h >> b & 1) for h in directions)}


def small_prints():
    rng = Random(26051)
    cases = [((), 0), ((), 6), ([corner((1,3,6), c) for c in range(8)], 8),
             ([(1, 2, 3), (1, -2, -3)], 5), ([(1, 2, 3), (-1, -2, -3)], 6)]
    sparse = parity_rows((1,2,3)) + parity_rows((1,4,5)) + parity_rows((1,6,7))
    initial = MergedProfilePrint(sparse, names=8)
    block = next(block for block in initial.clusters if block.bit_count() >= 2)
    a,b = [j+1 for j in range(7) if block >> j & 1][:2]
    # This new complete bank has two sites merged together, plus a previously
    # absent name. Its parent scopes contain pairs absent from the actual spectrum.
    cases.append((sparse + [corner((a,b,8), c) for c in range(8)], 9))
    for n in range(3, 10):
        for k in range(6):
            rows = []
            for _ in range(rng.randint(1, 6)):
                scope = rng.sample(range(1,n+1), 3)
                if k % 3 == 0:
                    clauses = parity_rows(scope, rng.randrange(2))
                elif k % 3 == 1:
                    clauses = [corner(scope, rng.randrange(8))]
                else:
                    clauses = [corner(scope, c) for c in rng.sample(range(8), rng.randint(2,8))]
                rows.extend(clauses)
            rng.shuffle(rows)
            cases.append((rows,n))

    atoms = terminal = 0
    for rows,n in cases:
        compact = MergedProfilePrint(rows, names=n)
        hist = [profile(rows,x) for x in range(1 << n)]
        directions = loss_directions(hist)
        rank = len(linear_span(directions)).bit_length()-1
        assert compact.rank == rank
        width = compact.base_width
        assert width == len(compact.clusters) and width-rank <= (width+1).bit_length()-1
        assert compact.width == (max(3,width) if rows else 0)
        assert len(compact.rows) == len(rows)
        assert all(len(row) == len(set(map(abs,row))) == 3 and
                   all(1 <= abs(x) <= compact.width for x in row) for row in compact.rows)
        if directions:
            legal = permitted_pairs(directions,n)
            pair = mergeable_pair(directions,n)
            assert (pair is None and not legal) or (pair is not None and tuple(sorted(pair)) in legal)
        images = set()
        for h in directions:
            projected = sum(((h & block).bit_count() % 2) << i
                            for i,block in enumerate(compact.clusters))
            assert projected.bit_count() == h.bit_count()
            images.add(projected)
        assert len(linear_span(images)) == 1 << rank
        assert not permitted_pairs(images,width)
        terminal += 1
        all_outputs = set()
        for x,old in enumerate(hist):
            y,v = compact.compress(x)
            assert 0 <= y < 1 << compact.width and 0 <= v < 1 << len(compact.free)
            assert compact.lift(y,v) == x
            assert old == profile(compact.rows,y) == compact.truth_counts(y)
            all_outputs.add((y,v))
        assert len(all_outputs) == (1 << n) == 1 << (compact.width + len(compact.free))
        atoms += len(hist)
    return atoms, terminal


def clique_control():
    rng = Random(231045)
    q = 16
    rows = []
    for p,(a,b) in enumerate(combinations(range(1,q+1), 2), q+1):
        rows.extend(parity_rows((a,b,p)))
    previous = ColoredProfilePrint(rows)
    assert previous.rank == 120 and previous.section == list(range(16,136))
    assert previous.width == 136 and len(previous.color_masks) == 16
    compact = MergedProfilePrint(rows)
    assert compact.rank == compact.width == 120
    for x in (0, (1 << 136)-1, *(rng.getrandbits(136) for _ in range(36))):
        y,v = compact.compress(x)
        assert compact.lift(y,v) == x
        assert profile(rows,x) == profile(compact.rows,y) == compact.truth_counts(y)
    return len(rows), previous.width, compact.width


def projective_lines():
    rng = Random(9883)
    results = []
    for d in (2,3,4,5):
        n = (1 << d)-1
        triples = {(a,b,a^b) for a,b in combinations(range(1,n+1),2) if a^b > b}
        pairs = Counter(pair for triple in triples for pair in combinations(triple,2))
        assert pairs == Counter(combinations(range(1,n+1),2))
        rows = [row for scope in sorted(triples) for row in parity_rows(scope)]
        directions = {sum(1 << (v-1) for v in triple) for triple in triples}
        assert mergeable_pair(directions,n) is None
        compact = MergedProfilePrint(rows)
        assert (compact.rank, compact.base_width, compact.width) == (n-d,n,n)
        assert set(compact.clusters) == {1 << i for i in range(n)}
        words = range(1 << n) if n <= 7 else [rng.getrandbits(n) for _ in range(20)]
        for x in words:
            y,v = compact.compress(x)
            assert compact.lift(y,v) == x and profile(rows,x) == profile(compact.rows,y)
        results.append((d, len(triples), compact.rank, compact.width))
    return results


def physical_weights(decorated):
    raw_row = (-1,2,-3)
    anchor, last, blocks = print_native((raw_row,), decorated)
    masks = literal_masks(blocks[0])
    hist = {}
    tested = 0
    for truth in product((0,1), repeat=3):
        raw = sum((bit ^ (lit < 0)) << (abs(lit)-1) for lit,bit in zip(raw_row,truth))
        for root in (0,1):
            # The final closing pad is fixed to zero, leaving one copy of the local weight.
            fixed = raw | (root << (anchor-1))
            losses = Counter(loss(masks, fixed | (w << anchor)) for w in range(1 << (last-anchor-1)))
            k = sum(truth)
            if k in hist:
                assert hist[k] == losses
            hist[k] = losses
            tested += sum(losses.values())
    return hist, tested


def absolute_partition(rows, n, local):
    raw_sum = sum(prod(w**m for w,m in zip(local, profile(rows,x)))
                  for x in range(1 << n))
    return (1 << (len(rows)+1))*raw_sum


def checked_conditional(rows, n, full, dec, t):
    # The standalone literal printer starts private names immediately after
    # the last used site; the reprint API retains all n declared old names.
    used = {abs(lit) for row in rows for lit in row}
    sources = {v:full[v] for v in used}
    offset = n-max(used)
    private = {i-offset:b for i,b in full.items() if i > n}
    conditional_atom(rows,sources,{**sources,**private},dec,t)
    assert set(full) == set(range(1,n+2+len(rows)*(13 if dec else 10)))


def physical_controls():
    rng = Random(874132)
    rows = parity_rows((1,2,3)) + parity_rows((1,4,5), 0)
    compact = MergedProfilePrint(rows,names=7)
    secondary = OrdinaryRankPrint(compact.rows,names=compact.width)
    assert compact.names > compact.width
    atoms = draws = 0
    for dec in (False,True):
        hist, tested = physical_weights(dec)
        atoms += tested
        for t in (Fraction(1,3), COLD):
            local = [sum(count*t**e for e,count in hist[k].items()) for k in range(4)]
            original_z = absolute_partition(rows,compact.names,local)
            compact_z = absolute_partition(compact.rows,compact.width,local)
            assert original_z == (1 << len(compact.free))*compact_z
            actual_z, _ = compact.exact_native(t,dec,rng)
            assert actual_z == original_z
            for _ in range(2):
                z, small = secondary.exact_native(t,dec,rng)
                assert z == compact_z
                checked_conditional(compact.rows,compact.width,small,dec,t)
                y = sum(small[i] << (i-1) for i in range(1,compact.width+1))
                full = compact.complete_native(y,t,dec,rng)
                x = sum(full[i] << (i-1) for i in range(1,compact.names+1))
                assert compact.compress(x)[0] == y and profile(rows,x) == profile(compact.rows,y)
                checked_conditional(rows,compact.names,full,dec,t)
                draws += 1
    return atoms, draws


if __name__ == "__main__":
    print("exhaustive named profile atoms and terminal pair tests", small_prints(), flush=True)
    print("K16 clauses, fixed-pivot width and merged width", clique_control(), flush=True)
    print("projective-line equality for pair coalescing", projective_lines(), flush=True)
    print("literal private words and original full transfers", physical_controls(), flush=True)
