"""Endpoint constants, overlapping OR cycles, literal weighted clamps and full physical draws."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import exact_sweep, literal_masses, physical_fixture
from check_physical_gate_graph import body_fixture
from check_xor_output_parity_path import small
from disjoint_xor_parity_blocks import host_bound
from fractional_matching_orientations import ceiling_log2_ratio, residual_cdf
from joint_positive_path_heat_bath import JointPositivePath, PositiveRounds, from_joint_positive_clauses, perfect_parity_word
from passive_packet_perfect_sample import weighted_index


def constants():
    lam = F(1, 2**96)
    rate = host_bound(1)
    root_mass = 2*(120*lam+F(1008, 700*1024))/(1-8*rate)
    assert root_mass < F(1, 280) and rate < F(1, 64)
    assert F(101, 100)**200 > 2
    assert (1+lam)/2*F(101, 100)**2 < F(3, 5)
    assert 1/(1-48*lam) < F(101, 100)
    physical = 2*root_mass+2*F(3, 5)**121
    assert physical < F(1, 100)
    assert 48*lam/(1-48*lam) < 49*lam
    for exponent, limit in ((43, F(1, 20)), (44, F(1, 6))):
        odds = 49*lam*2**(2*exponent)*F(500, 499)
        assert odds/(1+odds) < limit and 4*limit+physical < F(3, 4)
    return float(physical)


def cycle(width):
    preferred = [(0, 1), (1, 0), (1, 1)]
    return [[((i, (i+1) % width), preferred) for i in range(start, width, 2)] for start in (0, 1)]


def cycle_partition(width, q, eta):
    # A step from a to b accounts for the pair (a,b) and the odd fugacity at b.
    a, b, c, d = 1, 0, 0, 1
    for _ in range(width):
        a, b, c, d = a*eta+b, (a+b)*q, c*eta+d, (c+d)*q
    return a+d


def cycle_checks(rng):
    q = F(48, 2**96)
    totals = transitions = draws = 0
    for exponent, width in product((43, 44), (4, 6, 8, 12, 32, 64)):
        eta = F(1, 2**exponent)
        tables = PositiveRounds(width, cycle(width), eta)
        total = cycle_partition(width, q, eta)
        assert eta**width*(1+q/eta**2)**(width//2) <= total <= eta**width*(1+q/eta**2)**width
        assert total/(1+q)**width < F(1, 2**((exponent-1)*width))
        totals += 1
        if width > 8:
            continue

        def mass(word):
            return q**word.bit_count()*eta**tables.failures(word)

        assert total == sum(map(mass, range(1 << width)))
        @lru_cache(maxsize=2*width)
        def prepare(exterior, free):
            weights = tables.restricted_weights(exterior, free)
            values = [exterior | sum(b << i for i, b in zip(free, z)) for z in weights]
            scores = [w*q**sum(z) for z, w in weights.items()]
            return lambda source: values[weighted_index(scores, source)]

        conditional = []
        for i in range(width):
            probabilities = {}
            for base in range(1 << width):
                if base & (1 << i):
                    continue
                other = base | (1 << i)
                weights = tables.restricted_weights(base, (i,))
                p = q*weights[1,]/(weights[0,]+q*weights[1,])
                assert mass(base)*p == mass(other)*(1-p)
                probabilities[base] = p
                transitions += 1
            conditional.append(probabilities)
        for i, probs in enumerate(conditional):
            influence = sum(max(abs(p-probs[base ^ (1 << j)]) for base, p in probs.items())
                            for j in range(width) if j != i)
            assert influence < F(3, 4)
        # Execute the same finite-horizon/rare-correction entry point as the physical adapter.
        precision = ceiling_log2_ratio(4/(q*eta**2))
        word = perfect_parity_word(width, {}, precision, width, prepare, mass, rng)
        assert 0 <= word < 1 << width
        draws += 1
    return totals, transitions, draws


def residual_checks(rng):
    masses = [F(30+(5*i % 9), 7+i % 2) for i in range(16)]
    steps, rare_bits = 32, 4
    law = [F(1, 16)]*16
    for _ in range(steps):
        law = exact_sweep(masses, law)
    target = [m/sum(masses) for m in masses]
    exact = [16*p-15*a for p, a in zip(target, law)]
    assert min(exact) > 0 and sum(exact) == 1
    for precision in (12, 25, 48):
        cumulative, error = residual_cdf(masses, steps, rare_bits, precision, weight_conversion=None)
        assert all(abs(v-sum(exact[:i+1])) <= error for i, v in enumerate(cumulative))

    class ForceRare(Random):
        def getrandbits(self, n):
            if n == 22 and not observed:
                return 0
            return super().getrandbits(n)

    observed = []
    def mass(word):
        observed.append(word)
        return masses[word]

    def no_block(*args):
        raise AssertionError("ordinary block draw on the forced rare branch")

    answer = perfect_parity_word(4, {}, 2, 4, no_block, mass, ForceRare(rng.randrange(2**24)))
    assert answer in range(16) and observed == list(range(16))
    return 48, len(observed)


def native_checks(rng):
    body, rows = physical_fixture()
    raw = literal_masses(body, rows)
    edges = [(i, i+1) for i in range(4)]
    indexed = [[((2, 0, 3), [(0, 1, 1), (1, 0, 0)]), ((1,), [])],
               [((1, 3), [(1, 0)]), ((0, 2), [(0, 1), (1, 0), (1, 1)])]]
    rounds = [[(tuple(edges[i] for i in sites), entries) for sites, entries in layer] for layer in indexed]
    target = JointPositivePath(body, rounds, F(1, 2**43), copies=2)
    true = [w*target.rounds.eta**target.rounds.failures(z) for z, w in enumerate(raw)]
    intervals = ratios = atoms = 0
    for free in ((2,), (3, 0), (2, 1, 3)):
        mask = sum(1 << i for i in free)
        for exterior in range(16):
            if exterior & mask:
                continue
            stage = target.block_stage(exterior, free)
            exact = 0
            full = 0
            for z in range(16):
                if z & ~mask != exterior:
                    continue
                pattern = tuple((z >> i) & 1 for i in free)
                local = stage.weights[pattern]*raw[z]
                assert local*true[exterior] == raw[exterior]*stage.weights[(0,)*len(free)]*true[z]
                exact += local
                full += true[z]
                ratios += 1
            lo, hi = local_interval(stage, F(1, 16))
            assert lo <= exact <= hi and hi <= F(17, 16)*lo
            assert full*stage.weights[(0,)*len(free)]*raw[exterior] == exact*true[exterior]
            intervals += 1
        pins = {i: i % 2 for i in range(4) if i not in free}
        bits, colors = target.prepare_sampler(pins)(rng)
        work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
        word = sum((work[2*i][0] ^ work[2*i+1][0]) << i for i in range(4))
        assert all(((word >> i) & 1) == b for i, b in pins.items())
        st = target.individual(word)
        parents = tuple(bits[v] for v in body.parent_ids)
        state = (bits[6],), work, colors
        assert st.atom_weight(parents, state) == literal_weight(rows, st.base, bits, colors) > 0
        atoms += 1
    return len(raw), intervals, ratios, atoms


def printed_checks():
    width = 4
    repeated = [(j, j+1) for j in range(width) for _ in range(24)]
    rows, _, parents = body_fixture(width+1, repeated, None, 1, 1, 13843)
    edges = [tuple(reversed(parents[i:i+2])) for i in range(width)]
    rounds = [[(tuple(edges[i] for i in sites), table) for sites, table in layer] for layer in cycle(width)]
    path = from_joint_positive_clauses(rows, 2, 31, rounds, F(1, 2**43))
    assert len(path.edges) == width and path.rounds.failures(0) == width
    for z in range(1 << width):
        assert sum(path.individual(z).syndromes.values()) == z.bit_count()
    return len(rows), len(path.body.stage.base.ports)


def complete_bundle(rng):
    body, rows = small(24, {})
    table = (((0, 1),), [(1,)])
    path = JointPositivePath(body, [[table], [table]], F(1, 2**43))
    bits, colors = path.prepare_sampler()(rng)
    work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
    stage = path.individual(sum(work[g][0] for g in path.individual(0).edge_groups[0]) % 2)
    parents = tuple(bits[v] for v in body.parent_ids)
    state = tuple(bits[v] for v in body.selector_ids), work, colors
    assert stage.allowed(work) and stage.atom_weight(parents, state) == literal_weight(rows, stage.base, bits, colors) > 0
    return len(rows), len(bits), len(colors)


if __name__ == "__main__":
    rng = Random(8312421)
    print("Physical contribution to the influence bound", constants(), flush=True)
    print("Cycle partitions, detailed-balance pairs and full heat-bath runs", cycle_checks(rng), flush=True)
    print("Rational residual boundaries and forced enumerated masses", residual_checks(rng), flush=True)
    print("Literal syndrome masses, weighted clamp sums, ratios and full atoms", native_checks(rng), flush=True)
    print("Relabeled 24-copy private rows and physical host vertices", printed_checks(), flush=True)
    print("Unpinned 24-copy draw (private rows, named bits, cyclic colors)", complete_bundle(rng), flush=True)
