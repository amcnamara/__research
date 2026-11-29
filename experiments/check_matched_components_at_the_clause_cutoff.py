"""Score the original clauses before and after gauge flips and brute-force the unmatched core."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from matched_components_at_the_clause_cutoff import margin_bound, plan, solve


def old_loss(rows, word):
    return sum(all(word[abs(v)] == int(v < 0) for v in row) for row in rows)


def triangle_scores(triangles, word, reference):
    bits = {**word, reference: 0}
    return tuple(len({bits[abs(v)] ^ int(v < 0) for v in row}) == 1 for row in triangles)


def independent_components(names, reference, triangles):
    parts = [{v} for v in (*names, reference)]
    for row in triangles:
        merged = set(map(abs, row))
        for component in parts.copy():
            if component & merged:
                merged |= component
                parts.remove(component)
        parts.append(merged)
    return {v: min(component) for component in parts for v in component}


def matched_size(neighbors):
    """Subset DP independently checks disjoint representatives, including an empty row."""
    all_sets = {frozenset()}
    for options in neighbors:
        all_sets |= {used | {v} for used in all_sets for v in options if v not in used}
    return max(map(len, all_sets))


def check_small(rows):
    policy = plan(rows)
    names = sorted({abs(v) for row in rows for v in row})
    reps = independent_components(names, policy.reference, policy.triangles)
    assert all((reps[v] == reps[w]) == (policy.representatives[v] == policy.representatives[w])
               for v in reps for w in reps)
    neighbors = [set(reps[abs(v)] for v in row) - {reps[policy.reference]} for row in policy.unpaired]
    rank = matched_size(neighbors)
    core = tuple(i for i in range(len(neighbors))
                 if matched_size(neighbors[:i]+neighbors[i+1:]) == rank)
    assert set(core) == set(policy.kept_core)
    kept = [policy.unpaired[i] for i in policy.kept]
    all_core = [policy.unpaired[i] for i in core]
    best = core_best = len(rows)
    for values in product((0, 1), repeat=len(names)):
        word = dict(zip(names, values))
        before = triangle_scores(policy.triangles, word, policy.reference)
        assert old_loss(rows, word) == sum(before) + old_loss(policy.unpaired, word)
        best = min(best, old_loss(rows, word))
        core_best = min(core_best, sum(before) + old_loss(all_core, word))
        lifted = policy.lift(word)
        assert set(lifted) == set(word)
        assert triangle_scores(policy.triangles, lifted, policy.reference) == before
        assert all(old_loss([row], word) == old_loss([row], lifted) for row in kept)
        assert old_loss(policy.unpaired, lifted) <= old_loss(kept, word) + policy.penalty
        assert old_loss(rows, lifted) == sum(before) + old_loss(policy.unpaired, lifted)
    assert best == core_best
    return 1 << len(names)


def signed_one_scope_and_random():
    corners = [tuple(v*s for v, s in zip((5, 11, 27), signs)) for signs in product((-1, 1), repeat=3)]
    tests = [tuple(row for i, row in enumerate(corners) if mask >> i & 1) for mask in range(1, 256)]
    rng = Random(29600)
    for _ in range(36):
        names = rng.sample(range(10, 85), 6)
        rows = [tuple(v*rng.choice((-1, 1)) for v in rng.sample(names, 3)) for _ in range(7)]
        rows.extend([rows[1], tuple(-v for v in rows[2])])
        rng.shuffle(rows)
        tests.append(rows)
    return len(tests), sum(map(check_small, tests))


def reference_and_protected_sites():
    rows = ((1, 2, 3), (1, 2, -3), (1, 4, 6), (1, 4, -6),
            (1, 5, 7), (1, 5, -7), (-1, -2, -4))
    policy = plan(rows)
    assert policy.kept == (0,) and policy.unpaired == ((-1, -2, -4),)
    names = {abs(v) for row in rows for v in row}
    ones = dict.fromkeys(names, 1)
    anchor = policy.representatives[policy.reference]
    naive = {v: bit ^ int(policy.representatives[v] == anchor) for v, bit in ones.items()}
    assert old_loss(rows, ones) == 1 and old_loss(rows, naive) == 3
    assert policy.lift(ones) == ones
    core = [tuple(-v if v == 1 else v for v in scope) for scope in combinations(range(1, 6), 3)]
    outside = (1, 2, 6)
    linked = plan(core+[outside])
    zero = dict.fromkeys(range(1, 7), 0)
    assert len(linked.kept) == 10 and outside not in [linked.unpaired[i] for i in linked.kept]
    assert old_loss([outside], zero) == 1 and old_loss([outside], linked.lift(zero)) == 0
    assert old_loss(core, {**zero, 1:1}) > old_loss(core, zero)
    return check_small(rows) + check_small(core+[outside])


def cycle_deficiency_tests():
    cycle = [tuple(1+(i+j)%8 for j in (0, 1, 2)) for i in range(8)]
    cycle.append((1, 4, 7))
    near = plan(cycle)
    assert near.penalty == 1 and len(near.kept_core) == 9 and not near.kept
    # In one source the first connected region pays one miss, the second retains all ten tests.
    other = [tuple(v+8 for v in row) for row in combinations(range(1, 6), 3)]
    union = plan(cycle+other)
    assert union.penalty == 1 and len(union.kept_core) == 19 and len(union.kept) == 10
    return check_small(cycle), (len(union.kept), union.penalty)


def leaf_extension(core, count):
    """The signs on the original scopes are unrestricted; only the private tail literals match."""
    maximum = max(abs(v) for row in core for v in row)
    a, b = map(abs, core[0][:2])
    return tuple(core) + tuple((a, -b, (maximum+j)*(-1)**j) for j in range(1, count+1))


def growing_core_and_old_cutoff():
    charges = []
    rng = Random(4141)
    for n in (7, 9, 12):
        # Each scope occurs just once, including the retained high-width part.
        sites = tuple(5+3*i for i in range(n))
        core = tuple(tuple(v*rng.choice((-1, 1)) for v in scope) for scope in combinations(sites, 3))
        rows = leaf_extension(core, len(core))
        policy = plan(rows)
        assert len(policy.unpaired) == len(rows) and len(policy.kept_core) == len(core)
        assert len(policy.kept) == len(core) and policy.penalty == 0 and margin_bound(policy) > 0
        # For every choice of core signs, a best old core word extends with zero additional loss.
        seed = dict.fromkeys({abs(v) for row in rows for v in row}, 0)
        lifted = policy.lift(seed)
        assert old_loss(rows, lifted) == old_loss(core, seed)
        assert all(lifted[i] == seed[i] for i in sites)
        # This particular family is inside the original cutoff even if the core is unsatisfiable:
        # a fair core has mean loss len(core)/8, and exactly half the rows are removable.
        assert Fraction(len(core), 8) < Fraction(3*len(rows), 32)
        word = solve(rows)
        assert word is not None and 32*old_loss(rows, word) < 3*len(rows)
        charges.append((n, len(rows), len(policy.kept), old_loss(rows, word)))
    # A rational equality in the no-triangle budget is a real boundary, not a strict certificate.
    core = tuple(combinations(range(1, 8), 3))[:24]
    for tail_count in (7, 8, 9):
        rows = leaf_extension(core, tail_count)
        policy = plan(rows)
        assert len(policy.kept) == 24 and policy.penalty == 0
        assert (margin_bound(policy) is not None) == (tail_count == 9)
    return charges


def native_word_controls():
    rows = list(combinations((3, 8, 17, 23, 41), 3))
    rows = [tuple(v if (i+j)%3 else -v for j, v in enumerate(row)) for i, row in enumerate(rows)]
    rows = leaf_extension(rows, len(rows)+3)
    policy = plan(rows)
    names = sorted({abs(v) for row in rows for v in row})
    raw_words = [policy.lift({v: int((i+k)%3==0) for i, v in enumerate(names)}) for k in range(3)]
    passed = solve(rows)
    assert passed is not None and 32*old_loss(rows, passed) < 3*len(rows)
    checks = []
    for decorated in (False, True):
        printed = [row for block in print_native(rows, decorated)[2] for row in block]
        for raw in [*raw_words, passed]:
            assert old_loss(printed, lift_named_word(rows, raw, decorated)) == old_loss(rows, raw)
        checks.append(4*len(printed))
    return len(rows), checks


def paired_tags_and_opposite_promises():
    """Stream the literal tag corners, including complementary rows on each paired scope."""
    p = 11
    q = p*p
    rng = Random(60011)
    samples = [([1]*q, [0]*q, [0]*q)]
    samples.extend(tuple([rng.getrandbits(1) for _ in range(q)] for _ in range(3))
                   for _ in range(3))
    singles = [0]*len(samples)
    paired = [0]*len(samples)
    positive = [0]*len(samples)
    monochrome = [0]*len(samples)
    occupied = bytearray(q**3)
    pairs = [[bytearray(q*q) for _ in range(3)] for _ in range(8)]
    tag_count = [0]*8
    for a in range(q):
        ax, ay = divmod(a, p)
        for b in range(q):
            bx, by = divmod(b, p)
            pair = a*q+b
            for h in range(p):
                u = (ax+bx+h)%p
                v = (ay+by+h*h)%p
                for tag in range(8):
                    c = p*u+(v+tag)%p
                    scope = q*pair+c
                    assert not occupied[scope]
                    occupied[scope] = 1
                    tag_count[tag] += 1
                    ab, ac, bc = pairs[tag]
                    ab[pair] += 1
                    ac[q*a+c] += 1
                    bc[q*b+c] += 1
                    for j, (aw, bw, cw) in enumerate(samples):
                        corner = 4*aw[a]+2*bw[b]+cw[c]
                        singles[j] += corner == tag
                        positive[j] += corner == 0
                        if tag < 4:
                            paired[j] += corner in (tag, 7-tag)
                            monochrome[j] += corner in (0, 7)
    L = 8*p**5
    assert tag_count == [p**5]*8 and sum(occupied) == L
    assert all(counts.count(p) == q*q for tag in pairs for counts in tag)
    assert paired == [L//8]*len(samples)
    assert positive[0] == monochrome[0] == 0
    # At p=11 the spectral lower estimate is valid but does not yet guarantee the old NO margin.
    assert all((L-8*x) <= 0 or p*(L-8*x)**2 <= L*L for x in singles)
    # cos(3 pi/5)=(1-sqrt(5))/4 > -1/3, as 45<49, so p3<1/10.
    assert 9*5 < 7**2
    p = 29
    L = 8*p**5
    m, D = 8*L, 6*L
    assert Fraction(D, m) == Fraction(3, 4)
    assert Fraction(1, 10)*L + Fraction(5, 8)*L < Fraction(3*m,32)
    # sqrt(29)>21/4. This rational lower bound charges every word on the NO source.
    assert 16*p > 21**2
    assert Fraction(L,8)*(7-Fraction(20,21)) > Fraction(3*m,32)
    return tag_count, 24*q*q, list(zip(singles, paired)), (m, D)


if __name__ == '__main__':
    print("All single-scope supports and shuffled signed components", signed_one_scope_and_random())
    print("Reference and retained-core controls", reference_and_protected_sites())
    print("Exact deficient core and independent charge choices", cycle_deficiency_tests())
    print("Complete distinct core and individually matched leaves", growing_core_and_old_cutoff())
    print("Full native row comparisons at both printers", native_word_controls())
    print("Parabolic tag sizes, pair marginals, NO literal counts and large promise", paired_tags_and_opposite_promises())
