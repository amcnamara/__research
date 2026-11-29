"""Exact corner, Fourier, matching and printed-word controls for planted five-row sources."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native
from coherent_index_queries_on_affine_sat import optimum_interval, tilt_squared_upper
from fano_ternary_component_decoder import weighted_heads
from heralded_parity_queries import walsh
from zero_loss_moments_on_the_printed_five_row_source import lift_word, signed_corner


def local_word(word, sites):
    return sum(((word >> (v-1)) & 1) << i for i, v in enumerate(sites))


def planted_corner(order, planted):
    return order[1] if planted == order[0] else order[0]


def loss_kernel(sites, distance):
    return F(3*distance, 8*sites) - F(distance*(distance-1), 4*sites*(sites-1))


def vote_error(reads):
    return F(sum(comb(reads, j)*7**j*5**(reads-j) for j in range((reads+1)//2)), 12**reads)


def allocate_reads(scopes, count):
    """Match count private clause addresses to each site of degree at least 3*count."""
    occurrences = defaultdict(list)
    for address, scope in enumerate(scopes):
        for position, site in enumerate(scope):
            occurrences[site].append((address, position))
    slots, neighborhoods = [], []
    for site, incident in sorted(occurrences.items()):
        if len(incident) >= 3*count:
            slots.extend([site]*count)
            neighborhoods.extend([incident]*count)
    match = weighted_heads(neighborhoods, [1]*len(slots))
    if len(match) != len(slots):
        raise AssertionError("incidence matching failed its Hall bound")
    allocated = defaultdict(list)
    for address, slot in sorted(match.items()):
        site = slots[slot]
        allocated[site].append((address, scopes[address].index(site)))
    return allocated


def decode(allocated, count, read_bit):
    """Return the majority word, using one actual forbidden-corner bit per address."""
    word = 0
    for site, addresses in allocated.items():
        if count % 2 != 1 or len(addresses) < count:
            raise ValueError("an odd number of available votes is required")
        ones = sum(1-read_bit(address, position) for address, position in addresses[:count])
        word |= int(2*ones > count) << (site-1)
    return word


def corner_and_distance_controls():
    orders = [order for phase in (0, 1)
              for order in permutations(x for x in range(8) if x.bit_count() % 2 == phase)]
    failed = Counter()
    local_checks = 0
    for planted, order in product(range(8), orders):
        corner = planted_corner(order, planted)
        assert corner != planted and corner.bit_count() % 2 == order[0].bit_count() % 2
        mask = literal_masks([signed_corner((1, 2, 3), corner)])
        for candidate in range(8):
            literal = loss(mask, candidate)
            assert literal == int(corner == candidate)
            failed[planted, candidate] += literal
            local_checks += 1
    table = (F(0), F(1, 8), F(1, 6), F(1, 8))
    for planted in range(8):
        for candidate in range(8):
            assert F(failed[planted, candidate], len(orders)) == table[(candidate^planted).bit_count()]
        for position in range(3):
            right = sum(((planted_corner(order, planted)^planted) >> position) & 1 for order in orders)
            assert F(right, len(orders)) == F(7, 12)
    for n in range(3, 65):
        for d in range(n+1):
            expected = sum(comb(d, j)*comb(n-d, 3-j)*table[j] for j in range(4))/comb(n, 3)
            assert expected == loss_kernel(n, d)

    # This repeated-scope finite control contains every ordering, so the kernel is exact.
    n = 8
    scopes = tuple(combinations(range(1, n+1), 3))
    patterns = [[local_word(word, scope) for scope in scopes] for word in range(1 << n)]
    pairs, passes = 0, 0
    total = len(scopes)*len(orders)
    for y, local_y in enumerate(patterns):
        for x, local_x in enumerate(patterns):
            misses = sum(failed[u, v] for u, v in zip(local_y, local_x))
            dist = (x^y).bit_count()
            assert misses == total*loss_kernel(n, dist)
            passed = 32*misses < 3*total
            assert 4*dist > n or passed
            assert not passed or 8*dist < 3*n
            pairs += 1
            passes += passed
    return local_checks, pairs, passes


def physical_controls(rng):
    # The seven lines are proper, connected, and pair-linear.
    scopes = [(1, 2, 3), (1, 4, 5), (1, 6, 7), (2, 4, 6),
              (2, 5, 7), (3, 4, 7), (3, 5, 6)]
    orders = []
    for _ in scopes:
        first = rng.randrange(8)
        orders.append((first, first^rng.choice((3, 5, 6))))
    allocations = allocate_reads(scopes, 1)
    chosen = [address for addresses in allocations.values() for address, _ in addresses]
    assert len(set(chosen)) == len(scopes) == len(allocations)
    scores = atom_tests = reads = 0
    for plant in range(128):
        corners = [planted_corner(order, local_word(plant, scope)) for order, scope in zip(orders, scopes)]
        clauses = [signed_corner(scope, corner) for scope, corner in zip(scopes, corners)]
        old_masks = literal_masks(clauses)
        returned = decode(allocations, 1, lambda i, j: int(clauses[i][j] < 0))
        reads += len(allocations)
        for site, ((i, j),) in allocations.items():
            assert ((returned >> (site-1)) & 1) == int(clauses[i][j] > 0)
        assert loss(old_masks, plant) == 0
        for decorated in (False, True):
            _, _, blocks = print_native(clauses, decorated)
            native_masks = literal_masks(row for block in blocks for row in block)
            for x in (plant, returned, rng.randrange(128), plant ^ 127):
                for anchor in range(2):
                    result = lift_word(clauses, x, decorated, anchor, False)
                    assert loss(native_masks, result) == loss(old_masks, x)
                    scores += len(native_masks)
            if plant < 4:
                t = F(1, 1 << 256)
                weights = [clause_weight((1,)*j+(0,)*(3-j), t, decorated) for j in range(4)]
                # Scale all four clause weights by a single power of two.
                denom = max(a.denominator for a in weights)
                integer = [int(denom*a) for a in weights]
                assert all(denom*a == v for a, v in zip(weights, integer))
                outside = total = 0
                for x in range(128):
                    weight = 1
                    for scope, f in zip(scopes, corners):
                        weight *= integer[(local_word(x, scope)^f).bit_count()]
                    total += weight
                    if 32*loss(old_masks, x) >= 3*len(scopes):
                        outside += weight
                    atom_tests += 1
                assert (outside << (18*len(scopes))) < total
    return reads, scores, atom_tests


def circuit_controls(rng):
    n = 8
    scopes = [(1, 2, 3), (4, 5, 6), (1, 4, 7), (2, 5, 8)]
    size, dim = 1 << n, 8*len(scopes)
    tests = circuits = readouts = 0
    for repeat in range(3):
        orders = []
        for _ in scopes:
            first = rng.randrange(8)
            orders.append((first, first^rng.choice((3, 5, 6))))
        records = [[planted_corner(order, local_word(y, scope)) for order, scope in zip(orders, scopes)]
                   for y in range(size)]
        # An answer character that distinguishes the first two corners has degree three.
        for h in (1, 2):
            signs = []
            for row in records:
                value = 0
                for i in range(h):
                    delta = orders[i][0]^orders[i][1]
                    value ^= int(bool(row[i] & (delta & -delta)))
                signs.append((-1)**value)
            assert max(i.bit_count() for i, v in enumerate(walsh(signs)) if v) == 3*h

        for h in range(3):
            # A complete-corner XOR into a three-bit answer register, interleaved with
            # public signed permutations and Hadamards that can mix answer and address.
            layers = [(rng.sample(range(dim), dim), [rng.choice((-1, 1)) for _ in range(dim)],
                       1 << rng.randrange(dim.bit_length()-1)) for _ in range(h+1)]
            outcomes = []
            for record in records:
                state = [1] + [0]*(dim-1)
                for stage, (perm, signs, bit) in enumerate(layers):
                    state = [signs[i]*state[j] for i, j in enumerate(perm)]
                    for i in range(dim):
                        if not i & bit:
                            left, right = state[i], state[i|bit]
                            state[i], state[i|bit] = left+right, left-right
                    if stage < h:
                        state = [state[i ^ record[i//8]] for i in range(dim)]
                assert sum(a*a for a in state) == 1 << (h+1)
                outcomes.append(state)
            radius = 1
            numerator = 0
            for column in zip(*outcomes):
                assert all(not a or i.bit_count() <= 3*h for i, a in enumerate(walsh(column)))
                tests += size
                masses = [a*a for a in column]
                numerator += max(masses[x]+sum(masses[x^(1 << j)] for j in range(n)) for x in range(size))
                readouts += size
            _, upper = optimum_interval(n, 3*h, radius, 20)
            assert F(numerator, size*(1 << (h+1))) <= upper
            circuits += 1
    return circuits, tests, readouts


def regular_vote_control(rng):
    # Each shift partitions all sites into triples. Every pair has a unique shift
    # because the side is odd. Assign each shift to one of its three site layers.
    side, per_site = 665, 221
    q, shifts = 3*side, 3*per_site
    scopes, allocated = [], defaultdict(list)
    for shift in range(shifts):
        group = shift//per_site
        for i in range(side):
            scope = (1+i, 1+side+(i+shift) % side, 1+2*side+(i+2*shift) % side)
            allocated[scope[group]].append((len(scopes), group))
            scopes.append(scope)
    assert len(allocated) == q and all(len(v) == per_site for v in allocated.values())
    assert sum(map(len, allocated.values())) == len(scopes)
    first = bytearray(rng.randrange(8) for _ in scopes)
    second = bytearray(a^rng.choice((3, 5, 6)) for a in first)
    results = []
    for plant in (0, (1 << q)-1, rng.getrandbits(q)):
        corners = bytearray(b if local_word(plant, scope) == a else a
                            for scope, a, b in zip(scopes, first, second))
        for count in (17, per_site):
            seen = set()

            def read_bit(address, position):
                assert address not in seen
                seen.add(address)
                return (corners[address] >> position) & 1

            candidate = decode(allocated, count, read_bit)
            distance = (plant^candidate).bit_count()
            missed = sum(local_word(candidate, scope) == c for scope, c in zip(scopes, corners))
            assert len(seen) == count*q and 32*missed < 3*len(scopes)
            results.append((count, distance, missed))
    return len(scopes), q, results


def prices():
    D = 8192
    rho = F(9, 16384)
    assert D*(1-rho) > 8160
    assert F(5, 64)+F(1, 100)+F(1, 10000) < F(3, 32)*(1-rho)
    assert F(27, 256)-F(1, 8192)-F(1, 100)-rho-F(3, 32) == F(429, 409600)
    assert F(1, 2048)+F(3, 2*(6144-662)) < F(4095, 4096*1024)
    assert vote_error(17) < F(255, 1024) < vote_error(15)
    assert vote_error(221) < F(1, 160) and F(207, 80)**1024 < 48**255
    alpha, delta = F(3, 256), F(25, 64)
    assert (1-2*alpha)**2+(1-2*delta)**2 == F(16409, 16384)
    a, b, base = F(123, 128), F(107, 128), F(99991, 100000)
    assert tilt_squared_upper(a, b)**256 < base**256*a**200*b**6
    return base


if __name__ == "__main__":
    rng = Random(907313)
    print("local literal scores, eight-site word pairs and strict passes", corner_and_distance_controls())
    print("matched literal reads, printed row scores and cold projected masses", physical_controls(rng))
    print("interleaved corner circuits, Fourier coefficients and candidate centers", circuit_controls(rng))
    print("exact coherent benchmark and majority error rates", prices(), float(vote_error(17)), float(vote_error(221)))
    print("pair-linear vote fixture (clauses, sites, (reads/site, distance, failed clauses))", regular_vote_control(rng))
