"""Finite GF(2) response synthesis on signed ternary stars."""

from itertools import combinations, product
from random import Random

from rank_one_intertwiner_groups import basis, reduce_word
from three_hole_augmentations import two_sat


def bit_list(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def monomials(n, degree):
    return [sum(1 << i for i in support) for k in range(degree+1)
            for support in combinations(range(n), k)]


def feature(word, supports):
    return sum(1 << j for j,s in enumerate(supports) if (word & s) == s)


def allowed(word, cnf):
    return all((word & mask) != hole for mask,hole in cnf)


def model(n, cnf):
    clauses = []
    for mask,hole in cnf:
        if not mask:
            return None
        literals = [(-bit.bit_length() if hole & bit else bit.bit_length()) for bit in bit_list(mask)]
        clauses.append((literals[0],literals[-1]))
    word = two_sat(n,clauses)
    return None if word is None else sum(1 << (i-1) for i in word)


def closure_samples(n, cnf, supports):
    offset = model(n,cnf)
    if offset is None:
        return set()
    closures = [1 << j for j in range(n)]
    exclusions = []
    for mask,hole in cnf:
        relative = hole ^ (mask & offset)
        assert relative
        if relative == mask:
            exclusions.append(mask)
        else:
            # Excluding (one at i, zero at j) gives i -> j.
            closures[relative.bit_length()-1] |= mask
    for j in range(n):
        for i in range(n):
            if (closures[i] >> j) & 1:
                closures[i] |= closures[j]
    samples = set()
    for seed in supports:
        word = 0
        for i in bit_list(seed):
            word |= closures[i.bit_length()-1]
        if all((word & m) != m for m in exclusions):
            samples.add(offset ^ word)
    assert all(allowed(w,cnf) for w in samples)
    return samples


def same_span(rows_a, rows_b):
    a,b = basis(rows_a),basis(rows_b)
    return len(a) == len(b) and all(not reduce_word(v,b) for v in a.values())


def coefficients(constraints):
    pivots = {}
    for row, rhs in constraints:
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row,rhs
                break
            lhs, value = pivots[j]
            row, rhs = row ^ lhs, rhs ^ value
        else:
            if rhs:
                return None
    answer = 0
    for j in sorted(pivots):
        row,rhs = pivots[j]
        answer |= (rhs ^ ((row & answer).bit_count() & 1)) << j
    return answer


def test_synthesis(n, slices, degree, origin=None):
    supports = monomials(n,degree)
    values = [feature(w,supports) for w in range(1 << n)]
    sample_rows = []
    full_rows = []
    contexts = 0
    for b in (0,1):
        forced = [w for w in range(1 << n) if allowed(w,slices[b]) and not allowed(w,slices[b^1])]
        full_rows.extend((values[w],b) for w in forced)
        for mask,hole in slices[b^1]:
            # To falsify the chosen opposing row, pin each boundary bit to
            # its entry in the forbidden pattern (forbid the opposite value).
            pins = [(i,(~hole) & i) for i in bit_list(mask)]
            cnf = slices[b] + pins
            samples = closure_samples(n,cnf,supports)
            direct = [values[w] for w in range(1 << n) if allowed(w,cnf)]
            sampled = [values[w] for w in samples]
            assert same_span(sampled,direct)
            assert len(basis(sampled)) == len(samples)
            sample_rows.extend((row,b) for row in sampled)
            contexts += 1
    if origin is not None:
        full_rows.append((values[0],origin))
        sample_rows.append((values[0],origin))
    # Compare the augmented constraints too, then check the returned ANF
    # on every forced word in original (non-gauged) coordinates.
    rhs_bit = len(supports)
    assert same_span([v | b << rhs_bit for v,b in full_rows],
                     [v | b << rhs_bit for v,b in sample_rows])
    found = coefficients(sample_rows)
    brute = coefficients(full_rows)
    assert (found is None) == (brute is None)
    if found is not None:
        assert all(((found & v).bit_count() & 1) == b for v,b in full_rows)
    return found is not None, contexts


def general_stars():
    rng = Random(98734)
    cases = contexts = 0
    for n in (3,4,5,6):
        for trial in range(18):
            slices = ([],[])
            for cnf in slices:
                for _ in range(rng.randrange(1,8)):
                    width = rng.choice((1,2,2))
                    mask = sum(1 << i for i in rng.sample(range(n),width))
                    cnf.append((mask,rng.randrange(1 << n) & mask))
            for degree in range(4):
                _, count = test_synthesis(n,slices,degree)
                contexts += count
                cases += 1
    # Empty slices, impossible slices, equivalence, and independent variables.
    for slices in (([],[]), ([],[(0,0)]), ([(0,0)],[(0,0)]),
                   ([(3,1),(3,2)],[(6,6),(5,1)])):
        for d in range(4):
            _, count = test_synthesis(3,slices,d)
            contexts += count
            cases += 1
    return cases,contexts


def independent_sets(n, edges):
    return [x for x in range(1 << n) if all((x & e) != e for e in edges)]


def arm_slices(nx,ny,g,h):
    zero_x = [(1 << i,1 << i) for i in range(nx)]
    zero_y = [(1 << (nx+i),1 << (nx+i)) for i in range(ny)]
    return ([(e,e) for e in g] + zero_y,
            zero_x + [(e << nx,e << nx) for e in h])


def arm_control():
    edges = [3,5,6]
    graphs = [tuple(e for j,e in enumerate(edges) if mask >> j & 1) for mask in range(8)]
    cases = 0
    for g,h in product(graphs,repeat=2):
        slices = arm_slices(3,3,g,h)
        arms = [independent_sets(3,edges) for edges in (g,h)]
        ag,ah = [max(map(int.bit_count,w)) for w in arms]
        for origin, predicted in ((0,ah),(1,ag),(None,min(ag,ah))):
            # Fixing the value at the only tie swaps the degree obligation
            # between arms, allowing genuinely different minimum degrees.
            assert not test_synthesis(6,slices,predicted-1,origin)[0]
            assert test_synthesis(6,slices,predicted,origin)[0]
            cases += 1
        for x in arms[0]:
            assert (sum((x & s) == s for s in arms[0]) & 1) == int(x == 0)
        for y in arms[1]:
            assert (sum((y & s) == s for s in arms[1] if s) & 1) == int(y != 0)
    return cases


def multiply(x,y,modulus=0b10011):
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x.bit_length() == modulus.bit_length():
            x ^= modulus
        y >>= 1
    return result


def hashed_nonzero(x,seed,length):
    value = 0
    for i in reversed(range(length)):
        value = multiply(value,seed) ^ (x >> i & 1)
    return int(value != 0)


def shared_seeds():
    # Different stars share boundary sites. With their X arms fixed zero and
    # no independence edges on these Y arms, every joint boundary is legal.
    forms = [(0,1,2,3,4),(1,2,3,4,5),(0,2,4,6),(1,3,5,6)]
    inputs = 0
    least = 16
    universal = set(range(16))
    for w in range(128):
        ys = [sum((w >> i & 1) << j for j,i in enumerate(scope)) for scope in forms]
        good = [seed for seed in range(16)
                if all(hashed_nonzero(y,seed,len(s)) == int(y != 0) for s,y in zip(forms,ys))]
        assert len(good) >= 16-sum(y.bit_length()-1 for y in ys if y) >= 2
        universal.intersection_update(good)
        least = min(least,len(good))
        inputs += 1
    # A 5-bit arm exceeds the 4-bit field dimension, so no single seed can
    # recover every word, though one seed works jointly at each fixed word.
    assert not universal
    return inputs,least


def projected_seed_control():
    # This control uses the theorem's field size and number of projection bits.
    # For each evaluated bank, store the successful second multipliers as a bitset.
    field_size = 256
    modulus = 0x11B
    projection = 31
    full = (1 << field_size)-1
    multipliers = [sum(1 << c for c in range(field_size)
                       if multiply(c, value, modulus) & projection)
                   for value in range(field_size)]
    assert all(mask.bit_count() == 248 for mask in multipliers[1:])
    scopes = [(0,1,2,3,4),(1,2,3,4,5),(0,2,4,6),(1,3,5,6)]
    good = []
    for bank in range(32):
        at = []
        for seed in range(field_size):
            value = 0
            for bit in reversed(range(bank.bit_length())):
                value = multiply(value, seed, modulus) ^ ((bank >> bit) & 1)
            at.append(multipliers[value] if bank else full)
        good.append(at)
    minimum = field_size**2
    for word in range(128):
        banks = [sum(((word >> i) & 1) << j for j,i in enumerate(scope)) for scope in scopes]
        count = sum((good[banks[0]][a] & good[banks[1]][a] &
                     good[banks[2]][a] & good[banks[3]][a]).bit_count()
                    for a in range(field_size))
        minimum = min(minimum, count)
    assert minimum > field_size**2//2
    return minimum,field_size**2


if __name__ == "__main__":
    cases,contexts = general_stars()
    arms = arm_control()
    words,least = shared_seeds()
    print(f"{cases} degree/signed-star settings, {contexts} pinned 2CNF contexts vs full evaluation spans.")
    print(f"{arms} exact degree thresholds on 64 graph pairs, with free or specified tie value.")
    print(f"Four overlapping OR responses on {words} boundaries; at least {least} of 16 common seeds succeeded.")
    print("The theorem-sized field and five-bit projection passed on each boundary:", projected_seed_control())
