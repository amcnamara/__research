"""Row branching and check hashing on a connected signed tripartite source.

Every full matrix dependency is constant on certain row cycles. Gaussian
elimination finds these dependencies from the actual printed rows. The
single-check relaxation admits a cheap common vector at conflicting prefixes.
The hash oracle sees every discrepancy of a cheaper matching, with coincident
syndromes counted once. No optimization package is required.
"""

from functools import cache
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

from near_parity_signs_for_blind_row_bases import sign_from_matching
from odd_bases_on_signed_source_clauses import odd_equation


def cycle_source(bits):
    groups, size = (1 << bits)-1, 4*bits
    # Each row gets one site from each part. Alternating A and B pair sites
    # make each group a cycle. Shared C sites impose the simplex equations.
    A = groups*size//2
    next_c = 2*A+2*bits+1
    rows, private = [], []
    for j in range(1, groups+1):
        cs = [2*A+2*l+copy+1 for l in range(bits) if j >> l & 1 for copy in (0, 1)]
        first_private = len(cs)
        half = (size-first_private)//2
        cs += list(range(next_c, next_c+half))*2
        next_c += half
        private.append(tuple(range(len(rows)+first_private, len(rows)+size)))
        for i,c in enumerate(cs):
            rows.append(((j-1)*size//2+i//2+1, A+(j-1)*size//2+(i-1)%size//2+1, c))
    assert all(a <= A < b <= 2*A < c for a,b,c in rows)
    conflicts = [sum(1 << j for j,r in enumerate(rows) if set(r).intersection(row))
                 for row in rows]
    reached = 1
    while True:
        grown = reached
        for j in indices(reached):
            grown |= conflicts[j]
        if grown == reached:
            break
        reached = grown
    assert reached == (1 << len(rows))-1
    planted = sum(1 << group[0] for j,group in enumerate(private,1) if j%2 == 0)
    rng = Random(180079+bits)
    unsigned_signs = sign_from_matching(rows, set(indices(planted)), rng)
    switch = rng.getrandbits(next_c-1)
    signed = [tuple(-v if switch >> (abs(v)-1) & 1 else v for v in row) for row in unsigned_signs]
    matrix = [odd_equation(row) for row in signed]
    rhs = sum(b << j for j,(_,b) in enumerate(matrix))
    misses = sum((((row & switch).bit_count() & 1) ^ b) << j for j,(row,b) in enumerate(matrix))
    assert misses == planted
    assert all(any(bool(switch >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in signed)
    return [row for row,_ in matrix], rhs, private, planted, conflicts


def indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length()-1
        word ^= bit


def kernel(rows):
    pivots, checks = {}, []
    for i, row in enumerate(rows):
        support = 1 << i
        while row and row.bit_length() in pivots:
            other, labels = pivots[row.bit_length()]
            row ^= other
            support ^= labels
        if row:
            pivots[row.bit_length()] = row, support
        else:
            checks.append(support)
    return checks


def syndrome(v, checks):
    return sum(((v & check).bit_count() % 2) << j for j,check in enumerate(checks))


def span(basis):
    words = [0]
    for v in basis:
        words.extend([w ^ v for w in words])
    return words


def collapse(check, groups, per_group):
    mask = (1 << per_group)-1
    result = 0
    for j in range(groups):
        field = (check >> (per_group*j)) & mask
        assert field in (0, mask)
        if field:
            result |= 1 << j
    return result


def representatives(free, private):
    addresses = []
    for group in private:
        available = [j for j in group if free >> j & 1]
        if not available:
            return None
        addresses.append(available[0])
    return addresses


def atom_control(check, pin, pool, closed, rhs):
    """Explicit matching atoms on real rows, with one common rational marginal."""
    inside = [j for j in pool if check >> j & 1]
    external = sum(1 << j for j in pool if not (check >> j & 1))
    w = len(inside)
    parity = ((rhs ^ pin) & check).bit_count()%2
    weights = range(parity, w+1, 2)
    lo = max(i for i in weights if 3*i <= w)
    hi = min(i for i in weights if 3*i >= w)
    upper = F(w-3*lo,3*(hi-lo)) if hi != lo else F(0)
    accum = dict.fromkeys(pool,F(0))
    total = F(0)
    atoms = 0
    for count, layer in [(lo,1-upper),(hi,upper)]:
        if not layer:
            continue
        for subset in combinations(inside,count):
            local = pin | sum(1 << j for j in subset)
            for outside, factor in [(0,F(2,3)), (external,F(1,3))]:
                word = local | outside
                assert ((word ^ rhs) & check).bit_count()%2 == 0
                assert all((closed[j] & word) == 1 << j for j in indices(word))
                prob = layer*factor/comb(w,count)
                total += prob
                for j in indices(word ^ pin):
                    accum[j] += prob
                atoms += 1
    assert total == 1 and set(accum.values()) == {F(1,3)}
    return atoms


@cache
def pair_profile(sizes, first_rhs, second_rhs):
    """Rational layer mixtures for one rank-two syndrome at mean 1/3 per slot.

    The three nonzero column types are 10,01,11. Their parity words are
    (first_rhs,second_rhs,0) and its complement. At most one class has size
    zero or one because the sum of every two sizes is a nonzero check weight
    and is at least three. Force its odd probability to zero or 1/3. If a
    class has size two, a singleton odd layer has size one; its needed mean
    2/3 is feasible exactly when its odd probability is at most 2/3. A zero
    class cannot coexist with a size-two class. Larger classes allow mean
    size/3 even at either fixed parity.
    """
    base = (first_rhs,second_rhs,0)
    flip = F(1,2)
    for i, size in enumerate(sizes):
        assert all(size+other >= 3 for j,other in enumerate(sizes) if j != i)
        if size < 2:
            required_odd = F(size,3)
            flip = 1-required_odd if base[i] else required_odd
    for size, bit in zip(sizes, base):
        odd = 1-flip if bit else flip
        min_mean = odd
        max_mean = size - (1-odd if size%2 else odd)
        desired = F(size,3)
        assert min_mean <= desired <= max_mean
        high = (desired-min_mean)/(max_mean-min_mean) if max_mean > min_mean else F(0)
        # Given the parity, mix its lowest and highest layers with this same
        # high-layer probability, then choose uniformly in the chosen layer.
        actual = F(0)
        for parity, prob in ((0,1-odd), (1,odd)):
            if prob:
                largest = size-((size-parity)%2)
                assert parity <= largest
                actual += prob*((1-high)*parity+high*largest)
        assert actual == desired
    return True


def pair_restrictions(selected, pin_rhs, groups, size):
    types = [0]+[collapse(c,groups,size) for c in selected]
    targets = [0]+[(c & pin_rhs).bit_count()%2 for c in selected]
    weights = [v.bit_count() for v in types]
    tested = 0
    for i in range(1,len(types)):
        for j in range(i+1,len(types)):
            # Enumerate each rank-two check space once, via its two least IDs.
            if i ^ j <= j:
                continue
            both = (types[i] & types[j]).bit_count()
            assert pair_profile((weights[i]-both,weights[j]-both,both),targets[i],targets[j])
            tested += 1
    assert 6*tested == len(selected)*(len(selected)-1)
    return tested


def branch_control(bits, max_depth):
    rows, rhs, private, planted, closed = cycle_source(bits)
    checks = kernel(rows)
    groups, size = len(private), len(rows)//len(private)
    assert len(checks) == groups-bits
    reduced = [collapse(c,groups,size) for c in checks]
    for check in reduced:
        columns_xor = 0
        for j in indices(check):
            columns_xor ^= j+1
        assert columns_xor == 0   # Every nonzero dual therefore has weight at least three.
    all_raw = (1 << len(rows))-1
    k = planted.bit_count()
    assert k == (1 << (bits-1))-1
    shapes = tuple(range(1,groups+1))
    image = [sum(((j & v).bit_count()%2) << t for t,j in enumerate(shapes))
             for v in range(1 << bits)]
    p_types = sum(1 << j for j in range(groups) if j%2)
    assert min((p_types ^ w).bit_count() for w in image) == k
    assert len(set(image)) == 1 << bits and syndrome(rhs ^ planted, checks) == 0
    assert all(closed[j] & planted == 1 << j for j in indices(planted))

    if bits == 4:
        selected = span(checks)[1:]  # All 2047 individual weighted parity restrictions.
    else:
        rng = Random(117)
        selected = [checks[rng.randrange(len(checks))] for _ in range(24)]
        for _ in range(64):
            check = 0
            for c in checks:
                if rng.getrandbits(1):
                    check ^= c
            if check:
                selected.append(check)

    stats = [0,0,0,0,0,0]
    delta = max(x.bit_count()-1 for x in closed)
    def visit(pins, zeros, deleted, depth):
        forbidden = zeros | pins
        for i in indices(pins):
            forbidden |= closed[i]
        assert forbidden == deleted
        assert deleted.bit_count() <= zeros.bit_count()+(delta+1)*pins.bit_count()
        pool = representatives(all_raw ^ deleted, private)
        assert pool is not None
        active = sum(1 << i for i in pool)
        assert all(closed[i] & active == 1 << i for i in pool)
        assert all(not (closed[i] & pins) for i in pool)
        assert 3*pins.bit_count()+groups < 3*k
        atom_profiles = set()
        for c in selected:
            size_check = (active & c).bit_count()
            parity = ((rhs ^ pins) & c).bit_count()%2
            # On the checked slots, choose an exchangeable subset conditional
            # on one of two allowed counts straddling size_check/3. Off-check
            # slots have ordinary Bernoulli(1/3) laws. All outcomes are matchings.
            assert size_check >= 3 and 3*parity <= size_check
            largest = size_check-((size_check-parity) % 2)
            assert size_check <= 3*largest
            if bits == 4 and (size_check,parity) not in atom_profiles:
                stats[4] += atom_control(c,pins,pool,closed,rhs)
                atom_profiles.add((size_check,parity))
            stats[0] += 1
        if bits == 4:
            stats[5] += pair_restrictions(selected,rhs ^ pins,groups,size)
        stats[1] += 1
        if depth == max_depth:
            stats[2] += 1
            return
        # Pick different branches adaptively, with an additional zero query
        # whenever an already selected matching row has a forced neighbor.
        if pins:
            forced = deleted & ~(pins | zeros)
            assert forced
            assert all(any(closed[j] >> i & 1 for j in indices(pins)) for i in indices(forced))
            stats[3] += 1
        free = list(indices(all_raw ^ deleted))
        idx = free[(71*depth+17*pins.bit_count()+3*zeros.bit_count()) % len(free)]
        visit(pins, zeros | (1 << idx), deleted | (1 << idx), depth+1)
        visit(pins | (1 << idx), zeros, deleted | closed[idx], depth+1)
    visit(0,0,0,0)
    assert stats[2] == 1 << max_depth
    return stats, checks, rhs, private, image, k


def hash_control(checks, rhs, private, k):
    full_rank = len(checks)
    target = syndrome(rhs, checks)
    type_columns = [syndrome(1 << group[0], checks) for group in private]
    # Actual rows in each type have the same signature. Every type mask occurs
    # as a matching, on exactly that set of private representatives.
    residuals = span(type_columns)
    cheap = {target ^ s for i,s in enumerate(residuals) if i.bit_count() < k}
    assert 0 not in cheap
    count = len(cheap)
    assert count == (1 << full_rank)-1  # Every smaller rank leaves a cheaper matching.
    draws = (count-1).bit_length()+2
    assert 4*count <= 1 << draws
    # For each check all hits are computed directly on the finite syndrome
    # matrix. Uniform independent checks then give exactly count/2**draws
    # expected unexcluded, distinct nonzero discrepancies.
    counts = [sum((s & h).bit_count()%2 == 0 for s in cheap) for h in range(1 << full_rank)]
    assert sum(counts) == count*(1 << (full_rank-1))
    rng = Random(891)
    separated = 0
    for _ in range(128):
        hashes = [rng.randrange(1 << full_rank) for _ in range(draws)]
        survivors = [s for s in cheap if all((s&h).bit_count()%2 == 0 for h in hashes)]
        separated += not survivors
    assert separated > 0
    return count, draws, full_rank, separated


@cache
def abstract_leaves(ones_left, columns_left, delta):
    if min(ones_left, columns_left) < 0:
        return 1
    return (abstract_leaves(ones_left,columns_left-1,delta)
            +abstract_leaves(ones_left-1,columns_left-delta-1,delta))


if __name__ == "__main__":
    short, checks, rhs, private, _, k = branch_control(4,1)
    long, *_ = branch_control(5,4)
    count, budget, rank, successes = hash_control(checks,rhs,private,k)
    print("rank, distinct cheaper discrepancies, hash budget, hashes succeeding out of 128:",
          rank, count, budget, successes)
    print("single-check hulls, nodes, leaves, forced neighbors, matching atoms, rank-two hulls:", short, long)
    for delta in range(8):
        for depth in range(1,9):
            assert abstract_leaves(depth-1,(delta+1)*(depth-1),delta) >= 1 << depth
