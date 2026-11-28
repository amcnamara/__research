"""Dispersed hard crossings, rational influence budgets and literal physical updates."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import physical_fixture, literal_masses_for_words
from check_physical_gate_graph import body_fixture
from check_warm_tables_across_hard_parity_blocks import exact_product_chain
from disjoint_xor_parity_blocks import host_bound
from joint_positive_path_heat_bath import PositiveRounds
from known_parent_xor_gas import BITS
from paired_hard_blocks_on_the_physical_path import PairedHardPath, from_paired_hard_clauses, merged_patterns
from sampler_local_views import mgg_edges
from scoring_warm_crossings_of_hard_blocks import WarmCrossingScores
from warm_tables_across_hard_parity_blocks import endpoint_weights, perfect_block_word


def constants():
    nu = F(120, 2**96)+F(1008, 800*1024)
    zeta = host_bound(1)
    physical = 24*nu/(1-8*zeta)+2*F(3, 5)**121
    series = F(1, 4)-F(1, 32)+F(1, 192)
    assert physical < F(7, 200) and 4*series+physical < F(19, 20)
    assert 4*F(1, 99)+physical < F(3, 40)
    assert zeta+12*nu+F(8, 99) < F(1, 8) and 18*nu+F(10, 99) < F(1, 8)
    assert F(4, 5)**4*(1-F(6, 500))/64 > F(1, 160)
    assert 2*49/(1-F(3, 500))/F(4, 5)**3 < 200
    for side in range(8, 25):
        edges = mgg_edges(side)
        assert len(edges) == 4*side*(side-1)
        assert 2*len(edges)+side**2 >= 8*side**2
    return round(float(physical), 8), round(float(4*series+physical), 8), round(float(18*nu+F(10, 99)), 8)


def cell_tables(edges):
    b = len(edges)//6
    hard, forced, warm = [], [], []
    patterns = ((0, 1, 0), (1, 0, 1))
    for i in range(b):
        for bands in ((0, 2, 4), (1, 3, 5)):
            hard.append((tuple(edges[j*b+i] for j in bands), patterns))
        forced.append(((edges[i], edges[b+i]), ((0, 1), (1, 0))))
        warm.append(((edges[2*b+i], edges[4*b+(i+1) % b]), ((0, 0), (1, 1))))
    return hard, forced, warm


def packed(scope, pattern):
    return sum(bit << i for i, bit in zip(scope, pattern))


def tables_and_domains():
    rng = Random(55773)
    comparisons = 0
    for n in range(2, 7):
        for _ in range(30):
            order = rng.sample(range(n), n)
            split = min(3, (n+1)//2)
            scopes = order[:split], order[split:]
            allowed = [tuple(p for p in product(BITS, repeat=len(s)) if rng.randrange(3)) for s in scopes]
            pair = (scopes[0][0], scopes[1][0])
            joins = [(pair, [p for p in product(BITS, repeat=2) if rng.randrange(2)])]
            forced = PositiveRounds(n, (joins, ()), F(99, 100))
            parts, support = merged_patterns(scopes, allowed, forced.tables)
            actual = {sum(packed(s, p) for s, p in zip(parts, choices)) for choices in product(*support)}
            expected = {z for z in range(1 << n)
                        if all(tuple(z >> i & 1 for i in s) in a for s, a in zip(scopes, allowed))
                        and not forced.failures(z)}
            assert actual == expected
            comparisons += 1 << n
    for dims in ((9, 2), (17, 3), (64, 2)):
        weights = [31+j % 11 for j in range(prod(dims))]
        for steps in (1, 2):
            exact = exact_product_chain(dims, weights, steps)
            vector = endpoint_weights(weights, dims, steps)
            assert exact == [F(v, sum(vector)) for v in vector]
            comparisons += len(weights)
    class ReadBudget(Exception):
        pass
    class Budget:
        def getrandbits(self, n):
            assert n == 4+4*(5+3+2)+10
            raise ReadBudget
    try:
        perfect_block_word(0, [range(17), range(8), range(4)], (31, 224, 768), 10, 4, None, None, Budget(), 20)
    except ReadBudget:
        pass
    else:
        raise AssertionError("large-domain correction budget was skipped")
    return comparisons


def reference_cycles():
    q = F(1, 1024)
    count = 0
    for n, eta in product((1, 2, 3, 4, 8, 16, 32, 64), (F(4, 5), F(99, 100))):
        hard, forced, warm = cell_tables(tuple(range(6*n)))
        indexed = PositiveRounds(6*n, (forced, warm), eta)
        parts, options = merged_patterns(*zip(*hard), indexed.tables[:n])
        assert len(parts) == n and all(len(v) == 2 for v in options)
        assert all(sum(v) == 3 for group in options for v in group)
        # Trace over the first triple's orientation. The unconstrained second triple has mass q+q^2.
        states = [[F(1), F(0)], [F(0), F(1)]]
        for _ in range(n):
            states = [[row[0]*q*eta+row[1]*q*q, row[0]*q+row[1]*q*q*eta] for row in states]
        incoming = (q+q*q)**n*(states[0][0]+states[1][1])
        joint = q**(3*n)*((1+eta)**n+(eta-1)**n)
        assert joint/incoming <= (2*q/eta**3)**n
        if n <= 4:
            explicit_in = explicit_joint = F(0)
            for selection in product(*(choices for _, choices in hard)):
                z = sum(packed(s, p) for (s, _), p in zip(hard, selection))
                weight = q**z.bit_count()*eta**sum((z & m) not in a for m, a in indexed.tables[n:])
                explicit_in += weight
                if all((z & m) in a for m, a in indexed.tables[:n]):
                    explicit_joint += weight
            assert explicit_in == incoming and explicit_joint == joint
        count += 1
    return count


def native(rng):
    intervals = conditionals = atoms = transfers = 0
    eta = F(99, 100)
    for n in (1, 2, 3):
        k = 6*n
        body, rows = physical_fixture(k, {i: i % 2 for i in range(k+1)})
        hard, forced, warm = cell_tables([(i, i+1) for i in range(k)])
        path = PairedHardPath(body, hard, forced, warm, eta, 2)
        score = WarmCrossingScores(path)
        words = {sum(v) for v in product(*score.patterns)}
        explicit = literal_masses_for_words(body, rows, words)
        weights = {w: mass*eta**path.rounds.failures(w) for w, mass in explicit.items()}
        for pins in ({}, {0: 0}, {k-1: 1}, {0: 0, n: 0}):
            good = {w: mass for w, mass in weights.items() if all(w >> i & 1 == v for i, v in pins.items())}
            lo, hi = score.count_interval(F(1, 8), pins)
            assert lo <= sum(good.values()) <= hi <= lo*F(9, 8)
            intervals += 1
        choices = score.patterns[0]
        free = path.blocks[0]
        outside = min(words) & ~score.masks[0]
        candidates = tuple(path.weighted_candidates(outside, free, path.patterns[0]))
        assert {w for w, _, _ in candidates} == {outside | w for w in choices}
        for w, stage, local in candidates:
            assert stage.syndromes == {e: w >> i & 1 for i, e in enumerate(path.edges)}
            assert local/eta**path.rounds.failures(w) == candidates[0][2]/eta**path.rounds.failures(candidates[0][0])
            low, high = local_interval(stage, F(1, 8))
            assert low <= explicit[w] <= high <= low*F(9, 8)
            conditionals += 1
        # Pin the other cell orientations, leaving an actual six-edge conditional update to draw.
        pins = {i: (outside >> i) & 1 for i in range(1, n)}
        draw_pins = [pins] if n <= 2 else []
        if n == 2:
            draw_pins.append({})
        for pins in draw_pins:
            bits, colors = path.prepare_sampler(pins)(rng)
            h = tuple(bits[v] for v in body.parent_ids)
            work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
            z = sum((work[2*i][0] ^ work[2*i+1][0]) << i for i in range(k))
            assert z in weights and all(z >> i & 1 == v for i, v in pins.items())
            completion = (bits[body.selector_ids[0]],), work, colors
            lw = literal_weight(rows, body.stage.base, bits, colors)
            assert lw == body.stage.atom_weight(h, completion)
            lo, hi = score.atom_probability(h, completion, F(1, 8), pins)
            total = sum(value for w, value in weights.items() if all(w >> i & 1 == v for i, v in pins.items()))
            assert lo <= F(lw*eta**path.rounds.failures(z), total) <= hi <= lo*F(9, 8)
            atoms += 1
        transfers += len(explicit)
    return intervals, conditionals, atoms, transfers


def invalid_contracts(rng):
    edges = [(i, i+1) for i in range(7)]
    body, _ = physical_fixture(7, {i: 0 for i in range(8)})
    hard = [((edges[i],), ((0,),)) for i in (0, 1)]
    forced = [((edges[0], edges[1]), ((0, 1), (1, 0)))]
    path = PairedHardPath(body, hard, forced, [], 1, 2)
    assert WarmCrossingScores(path).count_interval(F(1, 8)) == (0, 0)
    for make in (lambda: path.draw_parities(rng),
                 lambda: PairedHardPath(body, hard, forced, [((edges[0],), [])], 1, 2),
                 lambda: PairedHardPath(body, [(tuple(edges[i:i+3]), [tuple(0 for _ in edges[i:i+3])])
                                               for i in (0, 3, 6)],
                                        [((edges[0], edges[3], edges[6]), [(0, 0, 0)])], [], 1, 2)):
        try:
            make()
        except ValueError:
            pass
        else:
            raise AssertionError("an incompatible hard table specification was accepted")
    return 4


def printed():
    body_edges = [(i, i+1) for i in range(6) for _ in range(24)]
    rows, _, parents = body_fixture(7, body_edges, None, 1, 1, 8711)
    hard, forced, warm = cell_tables([tuple(reversed(parents[i:i+2])) for i in range(6)])
    path = from_paired_hard_clauses(rows, 2, 17, hard, forced, warm, F(99, 100), {parents[0]: 1})
    assert len(path.blocks) == 1 and len(path.blocks[0]) == 6 and len(path.patterns[0]) == 2
    assert all(sum(v) == 3 for v in path.patterns[0])
    return len(rows)


if __name__ == "__main__":
    print("Physical influence, full influence at 4/5 and counting budget at 99/100", constants(), flush=True)
    print("Literal hard assignments and wide-domain endpoints", tables_and_domains(), flush=True)
    print("Tied growing two-round reference partitions", reference_cycles(), flush=True)
    print("Empty, overlapping and oversized component controls", invalid_contracts(Random(714)), flush=True)
    print("Reordered 24-copy private rows", printed(), flush=True)
    print("Physical pin intervals, conditional entries, drawn atoms and literal syndromes", native(Random(119113)), flush=True)
