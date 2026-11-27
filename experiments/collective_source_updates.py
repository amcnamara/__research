"""Raw gated-clause Walsh bounds and two collective repairs; standard library only."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, exp, log, prod, sqrt
from random import Random


def walsh(values):
    out = list(values)
    stride = 1
    while stride < len(out):
        for j in range(0, len(out), 2*stride):
            for k in range(j, j+stride):
                a, b = out[k], out[k+stride]
                out[k], out[k+stride] = a+b, a-b
        stride *= 2
    return out


def sector_control(l=4):
    """A joint phase and a two-valued retained record, then the optimal leaf phase."""
    nwords = 1 << l
    target = 11
    sector = [0] * nwords
    optimal = [0] * nwords
    output = [0] * nwords
    zeros = 0
    for guards in range(4**l):
        active = sum(((guards >> (2*i)) & 3 == 0) << i for i in range(l))
        components = [[0]*nwords for _ in range(2)]
        phases = []
        for y in range(nwords):
            raw = (y ^ target) & active
            # Both the record and phase couple several guarded sites.
            address = (raw & 7).bit_count() % 2 ^ bool((raw & 10) == 10)
            sign = -1 if ((raw | (guards >> 2)) + raw*raw).bit_count() % 2 else 1
            components[address][y] = sign
            phases.append((-1)**raw.bit_count())
        transforms = [walsh(v) for v in components]
        # A collective sector-dependent phase that also reads all guard sites.
        # Retain both components and apply the final word measurement directly.
        for tr in transforms:
            rotated = [entry * (-1)**((s & guards).bit_count() + ((s*guards) >> 2 & 1))
                       for s, entry in enumerate(tr)]
            for y, amp in enumerate(walsh(rotated)):
                output[y] += amp**2
        optimal_transform = walsh(phases)
        for s in range(nwords):
            mass = sum(block[s]**2 for block in transforms)
            sector[s] += mass
            if s & ~active:
                assert mass == 0
                zeros += len(transforms)
            want = (nwords * (-1)**((target & active).bit_count()) if s == active else 0)
            assert optimal_transform[s] == want
            optimal[s] += want**2

    denom = 4**l * nwords**2
    p, opt = [[Q(w, denom) for w in values] for values in [sector, optimal]]
    assert sum(p) == sum(opt) == 1
    for z in (Q(1), Q(6, 5), Q(2), Q(5)):
        bound = ((3+z)/4)**l
        assert sum(w*z**s.bit_count() for s, w in enumerate(p)) <= bound
        assert sum(w*z**s.bit_count() for s, w in enumerate(opt)) == bound
    a = Q(1, 4)
    assert opt == [a**s.bit_count()*(1-a)**(l-s.bit_count()) for s in range(nwords)]
    # Align the two actual guard states independently in each Walsh sector.
    aligned = [sqrt(v)*(-1)**((s & target).bit_count()) for s, v in enumerate(opt)]
    amplitudes = walsh(aligned)
    q = 0.5 - sqrt(float(a*(1-a)))
    for y, amp in enumerate(amplitudes):
        errors = (y ^ target).bit_count()
        assert abs(amp*amp/nwords - q**errors*(1-q)**(l-errors)) < 1e-14
    assert (sum(sqrt(v) for v in p)**2/nwords) < (1-q)**l
    ordinary = [Q(w, denom*nwords) for w in output]
    assert sum(ordinary) == 1
    # Use unequal weights, including exact-site requirements and ignored sites.
    for zs in product([0, Q(1, 3), 1], repeat=l):
        def payoff(y):
            return prod(z for i, z in enumerate(zs) if (y ^ target) >> i & 1)
        envelope = prod(1-q+q*float(z) for z in zs)
        assert sum(w*payoff(y) for y, w in enumerate(ordinary)) <= envelope + 1e-14
        achieved = sum(amp**2/nwords*float(payoff(y)) for y, amp in enumerate(amplitudes))
        assert abs(achieved-envelope) < 1e-14
    return zeros, q


def site_bound(rho, q):
    z = rho*(1-q)/(q*(1-rho))
    a, b = (1+z)/2, (1-z)/2
    r = 1/sqrt(3)
    lo, hi = a+b*r, a+b/r
    assert 0 < lo < hi and abs((lo-a)*(hi-a)-b*b) < 1e-16
    assert abs((3*lo+hi)/4 - (1-q+q*z)) < 1e-15
    result = (1-q+q*z)/z**rho
    kl = rho*log(rho/q)+(1-rho)*log((1-rho)/(1-q))
    assert abs(result-exp(-kl)) < 1e-15
    return result


def small_image():
    for b, y, u, v, w in product(range(2), repeat=5):
        triple = u + 2*v + 4*w
        guard_flags = [int(triple == forbidden) for forbidden in range(1, 8)]
        leaf_flag = (y != b) and not (u or v)
        assert sum(guard_flags) + leaf_flag >= (y != b)
        correction = sum(row*f for row, f in enumerate(guard_flags, 1))
        new_triple = triple ^ correction
        assert new_triple == 0
        new_y = y ^ ((y != b) and not new_triple)
        assert new_y == b
    # Include a proper, uniquely satisfiable old 3CNF and its unsatisfiable
    # completion. Check classically that the extended minimum is unchanged.
    for old_rows in (range(1, 8), range(8)):
        for old in range(8):
            old_loss = sum(old == row for row in old_rows)
            losses = []
            for private in range(16):
                triple, y = private >> 1, private & 1
                losses.append(old_loss + int(triple != 0) + int(y == 0 and triple & 3 == 0))
            assert min(losses) == old_loss and losses.count(old_loss) == 1


def torus_rows(side):
    rows = []
    for y in range(side):
        for x in range(side):
            rows.append((x+side*y, (x+1) % side + side*y, x+side*((y+1) % side)))
    return rows


def syndrome(x, rows):
    return sum(((x & row).bit_count() % 2) << j for j, row in enumerate(rows))


def raw_parities(x, ports, right, omitted):
    defects = 0
    for j, (a, b, c) in enumerate(ports):
        if (omitted >> j) & 1:
            continue
        local = ((x >> a) & 1) | (((x >> b) & 1) << 1) | (((x >> c) & 1) << 2)
        wrong_rows = [w for w in range(8) if w.bit_count() % 2 != (right >> j & 1)]
        defects |= (sum(w == local for w in wrong_rows) % 2) << j
    return defects


def torus_check(side, omitted, rng, exhaustive=False):
    ports = torus_rows(side)
    rows = [sum(1 << p for p in row) for row in ports]
    n = len(rows)
    mask = (1 << n) - 1

    def inverse(defects):
        current = defects
        for _ in range(side-1):
            current = syndrome(current, rows)
        assert syndrome(current, rows) == defects
        return current

    c, f, required = (rng.getrandbits(n) for _ in range(3))
    if omitted:
        c, f, required = 0, 0, 0
    d, e = syndrome(c, rows), syndrome(f, rows)
    if exhaustive:
        words = product(range(1 << n), repeat=3)
    else:
        words = (tuple(rng.getrandbits(n) for _ in range(3)) for _ in range(12))
    projection = set()
    if omitted:
        witness = inverse(omitted)
        g = (witness & -witness).bit_length() - 1
    count = 0
    repairs = {}  # Small exhaustive cases reuse the same physical row checks.
    for u, v, leaf in words:
        initial = (u, v, leaf)
        for is_v, word, rhs in ((False, u, d), (True, v, e)):
            key = is_v, word
            if key not in repairs:
                flags = raw_parities(word, ports, rhs, omitted)
                assert flags == (syndrome(word, rows) ^ rhs) & ~omitted
                repairs[key] = word ^ inverse(flags)
            if is_v:
                v = repairs[key]
            else:
                u = repairs[key]
        active = ~(u ^ c) & ~(v ^ f) & mask
        leaf_flags = active & (leaf ^ required)
        leaf ^= leaf_flags
        assert raw_parities(u, ports, d, omitted) == raw_parities(v, ports, e, omitted) == 0
        assert active & (leaf ^ required) == 0
        if not omitted:
            assert (u, v, leaf) == (c, f, required)
        elif exhaustive and initial == (u, v, leaf):
            projection.add(((u >> g) & 1, (v >> g) & 1, (leaf >> g) & 1))
        count += 1
    if omitted and exhaustive:
        assert projection == set(product(range(2), repeat=3)) - {(0, 0, 1)}
    return count


def projection(word, sites):
    return sum(((word >> site) & 1) << i for i, site in enumerate(sites))


def primal_colors(clauses, n):
    adj = [set() for _ in range(n)]
    for sites, _ in clauses:
        assert len(set(sites)) == len(sites)
        for i in sites:
            adj[i].update(set(sites) - {i})
    colors = []
    for i in range(n):
        banned = {colors[j] for j in adj[i] if j < i}
        colors.append(next(c for c in range(len(banned)+1) if c not in banned))
    return colors


def covering_masks(colors, width=3):
    """Derandomize one new mask by its conditional expected coverage."""
    k = max(colors) + 1
    scopes = list(combinations(range(k), min(width, k)))
    remaining = {(scope, f) for scope in scopes for f in range(1 << len(scope))}
    total = len(remaining)
    masks = []
    while remaining:
        prefix = 0
        for i in range(k):
            def conditional_score(value):
                assigned = prefix | (value << i)
                score = 0
                for scope, f in remaining:
                    fixed = sum(j <= i for j in scope)
                    if not ((projection(assigned, scope) ^ f) & ((1 << fixed)-1)):
                        score += 1 << fixed
                return score
            if conditional_score(1) > conditional_score(0):
                prefix |= 1 << i
        missed = {(scope, f) for scope, f in remaining if projection(prefix, scope) != f}
        assert len(missed)*2**width <= (2**width-1)*len(remaining)
        remaining = missed
        masks.append(sum(((prefix >> c) & 1) << i for i, c in enumerate(colors)))
    assert total*(2**width-1)**(len(masks)-1) >= 2**(width*(len(masks)-1))
    return masks


def translated_readout():
    triples = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5),
               (1, 4, 6), (2, 3, 6), (2, 4, 5), (7, 1, 0)]
    clauses = [(scope, (5*i+3) % 8) for i, scope in enumerate(triples)]
    clauses += [(triples[0], 7), ((6, 7), 2), ((5,), 1)]
    n = 8
    colors = primal_colors(clauses, n)
    assert max(colors)+1 == 7
    masks = covering_masks(colors)
    for sites, _ in clauses:
        assert {projection(u, sites) for u in masks} == set(range(1 << len(sites)))
    columns = [[0]*len(clauses) for _ in masks]
    for i in range(n):
        ci = next(j for j, (scope, _) in enumerate(clauses) if i in scope)
        scope, f = clauses[ci]
        reps = {}
        for j, u in enumerate(masks):
            reps.setdefault(projection(u, scope), j)
        for local, j in reps.items():
            if (f ^ local) >> scope.index(i) & 1:
                columns[j][ci] |= 1 << i

    def raw(x):
        return sum((projection(x, scope) == f) << j for j, (scope, f) in enumerate(clauses))

    def logical_increment(raw_table):
        value = 0
        for col, flags in zip(columns, raw_table):
            for i, sites in enumerate(col):
                if flags >> i & 1:
                    value ^= sites
        return value

    size = 1 << n
    labels = [[sum(((sites & s).bit_count() % 2) << i for i, sites in enumerate(col))
               for col in columns] for s in range(size)]
    increments = []
    for x in range(size):
        raw_table = [raw(x ^ u) for u in masks]
        increments.append(logical_increment(raw_table))
        assert increments[-1] == x
        for s in range(size):
            phase = sum((flag & label).bit_count() for flag, label in zip(raw_table, labels[s])) % 2
            assert phase == (s & x).bit_count() % 2
    for x, w in product(range(size), repeat=2):
        first = x ^ w  # free work-controlled translation
        second = w ^ increments[first]  # word-to-work ADD via raw flags
        assert (first ^ second, second) == (w, x)
    return len(masks), size**2


def adaptive_transcripts():
    n, T = 3, 3
    pairs = list(combinations(range(n), 2))
    leaf_count = 4 * len(pairs)
    full = (1 << leaf_count)-1

    def active(core, pairs):
        return sum(1 << (4*j+projection(core, pair)) for j, pair in enumerate(pairs))

    masks = [active(core, pairs) for core in range(1 << n)]
    minimum = leaf_count
    for queries in product(range(1 << n), repeat=T):
        seen = 0
        for q in queries:
            seen |= masks[q]
        h = leaf_count - seen.bit_count()
        minimum = min(minimum, h)
        signatures = Counter(sum(((q >> i) & 1) << j for j, q in enumerate(queries))
                             for i in range(n))
        equal_pairs = sum(k*(k-1) for k in signatures.values())
        assert h >= equal_pairs and (equal_pairs+n)*2**T >= n*n
        assert h >= n-comb(T, T//2)
    assert minimum == 3

    fibers = {}
    for leaves in range(1 << leaf_count):
        transcript = []
        seen, seed = 0, 17
        for step in range(T):
            # Both translations depend on earlier full replies.
            core = ((seed >> 1) ^ seed ^ (3*step)) & ((1 << n)-1)
            translated_leaves = (seed*79 ^ (seed >> 3) ^ step) & full
            reply = (leaves ^ translated_leaves) & masks[core]
            seen |= masks[core]
            transcript.append(reply)
            seed = 31*seed + 13*reply + 2
        entry = fibers.setdefault(tuple(transcript), [seen, leaves & seen, 0])
        assert entry[:2] == [seen, leaves & seen]
        entry[2] += 1
    for seen, _, count in fibers.values():
        missing = leaf_count-seen.bit_count()
        assert count == 1 << missing and missing >= minimum
    best_average = Q(len(fibers), 1 << leaf_count)
    assert best_average <= Q(1, 1 << minimum)

    # Fixed minimizing array: any two columns of the 3x3 identity see three
    # patterns, so uniform guesses have identical success for all 4096 leaf words.
    seen = masks[1] | masks[2] | masks[4]
    assert (full ^ seen).bit_count() == minimum
    for known in range(1 << leaf_count):
        possible = {known & seen}
        for j in range(leaf_count):
            if not seen >> j & 1:
                possible |= {x ^ (1 << j) for x in possible}
        assert len(possible) == 1 << minimum and known in possible

    # n=17 known cores: six interior probes plus two constant probes suffice.
    signatures = list(combinations(range(6), 3))[:17]
    probe_rows = [0, (1 << len(signatures))-1]
    probe_rows.extend(sum((j in support) << i for i, support in enumerate(signatures))
                      for j in range(6))
    assert all({projection(row, pair) for row in probe_rows} == set(range(4))
               for pair in combinations(range(17), 2))
    return len(fibers), best_average, minimum


if __name__ == '__main__':
    zeros, q = sector_control()
    small_image()
    # The largest allowed input gap gives rho=1/16 after adding 2m leaves.
    bracket = site_bound(1/16, q)
    assert bracket < 1 and 1/16 < q
    l, radius = 512, 32
    actual = sum(comb(l, k)*q**k*(1-q)**(l-k) for k in range(radius+1))
    assert actual < bracket**l
    rng = Random(388)
    count = sum(torus_check(2, omit, rng, True) for omit in (0, 1))
    large = sum(torus_check(side, omit, rng) for side in (4, 8, 16) for omit in (0, 1))
    print(f"{zeros} forbidden joint Walsh amplitudes vanish; "
          f"81 weighted loss transforms checked; all 16 aligned outcomes realize iid leaf error {q:.9f}")
    print(f"At the full original budget rho=1/16 the verified one-site bound is {bracket:.9f} < 1")
    print(f"{count} exhaustive native torus updates and {large} larger updates through "
          f"768 sites; all raw clauses pass. The projected nonlinear solution set has size seven.")

    masks, phases = translated_readout()
    fibers, average, hmin = adaptive_transcripts()
    print(f"{masks} masks on seven colors; every site and all {phases} clean Walsh phases "
          f"and register swaps checked")
    print(f"{fibers} adaptive transcript fibers on 4096 words, exact optimal guess "
          f"{average} for this probing policy; minimax success 1/{1 << hmin}")
