"""Exact GF(8) controls for soft decoding from signed guard-conflict records."""

from fractions import Fraction as F
from itertools import product
from random import Random

from coded_tangent_readout import MUL, interpolate, prefix_roots
from learning_guard_clauses_from_raw_implications import raw_loss
from list_decoding_excluded_guard_buckets import field_values, identically_zero
from q_horn_certificates_across_guard_buckets import brute_right_oracle
from q_horn_guard_conflicts_and_rooted_right_components import cycle_compile


q, d = 8, 4
target = (5, 3, 6, 1)
unrelated = (2, 0, 4, 7)


def packed(word):
    return sum(c << (3*j) for j,c in enumerate(word))


def native_source():
    # Each disjoint signed triple retains exactly the planted local word.
    # All twelve bits tested by this original verifier are packed into P.
    w = packed(target)
    blocks = []
    for i in range(1,5):
        for pole, a, b in product((0,1), (-1,1), (-1,1)):
            block = (i, pole, a*(2*i-1), b*2*i)
            if raw_loss([block], w & 15, w >> 4) == 0:
                blocks.append(block)
    assert len(blocks) == 20
    assert [x for x in range(1 << 12) if raw_loss(blocks, x & 15, x >> 4) == 0] == [w]
    return blocks


def genuine_records():
    # Each law puts mass 1/5 on the five conflicts of one disjoint native pad.
    # These guards and private right sites occur outside the representative word.
    first = [(13,15,17), (-14,-16,-18), (-13,14), (-15,16), (-17,18)]
    second = [tuple((1 if l > 0 else -1)*(abs(l)+6) for l in c) for c in first]
    feasible = brute_right_oracle(cycle_compile(first+second))
    laws = []
    for support in (first,second):
        sites = sorted({abs(l) for c in support for l in c})
        assert any(feasible(dict(zip(sites,v))) for v in product((0,1),repeat=len(sites)))
        for c in support:
            false = {abs(l):int(l < 0) for l in c}
            assert not feasible(false)
            for i in false:
                assert feasible({j:v for j,v in false.items() if j != i})
        # Independent all-orientation minimum for this specified rational law.
        scores = []
        for bits in product((0,1), repeat=len(sites)):
            assigned = dict(zip(sites,bits))
            scores.append(F(sum(assigned[abs(l)] == (l > 0) for c in support for l in c),5))
        assert min(scores) == F(6,5)
        laws.append(tuple(F(c in support,5) for c in first+second))
    return laws


def check_tag_pins(Q):
    """Private native cycles implementing bounded-fanin XOR gates on representative bits.

    Only the named query guards are frozen. Every frozen-only row admits a right
    completion in every bucket, so minimal conflicts on the disjoint pads survive.
    The finite control does not perform degree reduction or the high-girth lift.
    """
    basis = [field_values(tuple(int(i//3 == j) << (i%3) for j in range(d))) for i in range(12)]
    values = field_values(target)
    bits = {i+1:packed(target) >> i & 1 for i in range(12)}
    next_guard = 25
    pin_checks = 0
    for z, a in product(range(q),range(1,q)):
        tags, local_clauses = [], []
        for j in range(Q.bit_length()-1):
            inputs = [i+1 for i,col in enumerate(basis) if MUL[a][col[z]] >> j & 1]
            left = inputs[0]
            for right in inputs[1:]:
                out = next_guard
                next_guard += 1
                for x,y in product((0,1), repeat=2):
                    # Forbid (x,y,1 XOR x XOR y).
                    local_clauses.append(((-1)**x*left,(-1)**y*right,(-1)**(1^x^y)*out))
                bits[out] = bits[left]^bits[right]
                left = out
            tag = next_guard
            next_guard += 1
            local_clauses.extend([(-tag,left),(tag,-left)])
            bits[tag] = bits[left]
            tags.append(tag)
        assert sum(bits[t] << j for j,t in enumerate(tags)) == MUL[a][values[z]] & (Q-1)
        assert all(any(bits[abs(l)] == (l>0) for l in c) for c in local_clauses)
        frozen_rows = [r for r in cycle_compile(local_clauses) if r[0] in tags]
        feasible = brute_right_oracle(frozen_rows)
        for b in range(Q):
            assert feasible({tag:b >> j & 1 for j,tag in enumerate(tags)})
            pin_checks += 1
    return pin_checks


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def analyze(raw, Q):
    """At one address center each multiplier over buckets, then pull back to u."""
    width = len(raw[0][0])
    centered = []
    for row in raw:
        means = [F(sum(t[i] for t in row), Q) for i in range(width)]
        centered.append([tuple(t[i]-means[i] for i in range(width)) for t in row])
    G = []
    for u in range(q):
        terms = [row[MUL[a][u] & (Q-1)] for a,row in enumerate(centered,1)]
        G.append(tuple(F(sum(r[i] for r in terms),q-1) for i in range(width)))
    upper = F(q*(Q-1),q-1)*F(sum(dot(r,r) for row in centered for r in row),(q-1)*Q)
    energy = sum(dot(g,g) for g in G)
    assert energy <= upper
    return G, energy, upper


def verify_operator(Q):
    # The row Gram proves the Hilbert-space inequality for arbitrary table dimension.
    rows = [[(int(MUL[a][u] & (Q-1) == b)-F(1,Q))/(q-1)
             for a in range(1,q) for b in range(Q)] for u in range(q)]
    eigenvalue = F(q*(Q-1),Q*(q-1)**2)
    for u,v in product(range(q), repeat=2):
        assert dot(rows[u],rows[v]) == eigenvalue*(int(u==v)-F(1,q))
    rng = Random(948+Q)
    for _ in range(8):
        raw = [[tuple(F(rng.randrange(-24,25),11) for _ in range(3)) for _ in range(Q)]
               for _ in range(q-1)]
        _, lhs, rhs = analyze(raw,Q)
        assert 0 < lhs <= rhs


def run_table(Q, laws, mode, original):
    reference = unrelated if mode == 'unrelated' else target
    values = field_values(reference)
    difference = tuple(x-y for x,y in zip(*laws))
    unit_squared = dot(difference,difference)
    means = [F(0)]*len(difference)
    points = {}
    ratio_numerator = energy = 0
    for z,t in enumerate(values):
        raw = []
        for a in range(1,q):
            row = []
            for b in range(Q):
                if mode == 'blind mean':
                    law = tuple((x+y)/2 for x,y in zip(*laws))
                elif mode == 'constant across buckets':
                    law = laws[(z+a)%2]
                else:
                    match = int(b == MUL[a][t] & (Q-1))
                    law = laws[(z%2)^match^1]
                row.append(law)
            raw.append(row)
        G, lhs, rhs = analyze(raw,Q)
        if mode in ('blind mean','constant across buckets'):
            assert lhs == rhs == 0
            continue
        assert lhs == rhs > 0
        for u,g in enumerate(G):
            # The true Hilbert norm is |coefficient| times one common constant.
            coefficient = dot(g,difference)/unit_squared
            assert g == tuple(coefficient*v for v in difference)
            peak = (-1)**z * F(Q-1,Q)
            assert coefficient == (peak if u == t else -peak/(q-1))
            points[z,u] = int(abs(coefficient)*(q-1)*Q/(Q-1))
            energy += coefficient**2
            if u == t:
                ratio_numerator += abs(coefficient)
                means = [x+y for x,y in zip(means,g)]
    assert not any(means)
    if not points:
        return None
    assert ratio_numerator**2/energy == q-1
    poly, degree, *_ = interpolate(points,d)
    roots, _ = prefix_roots(poly,d)
    above, formal = set(), set()
    for word in product(range(q),repeat=d):
        if sum(points[z,u] for z,u in enumerate(field_values(word))) > degree:
            above.add(word)
        if identically_zero(poly,word):
            formal.add(word)
    assert roots == formal and above == {reference} and above <= roots
    passed = {word for word in roots if not raw_loss(original,packed(word)&15,packed(word)>>4)}
    assert passed == ({target} if mode == 'planted' else set())
    return degree,len(roots),ratio_numerator**2/energy


def check_pullback_cover():
    # Guards 1,2 read the first two old bits, guard 3 their XOR,
    # and guard 4 the probe. Each clause prints a private negative triangle.
    def forbid(pattern):
        return tuple(-i if b else i for i, b in sorted(pattern.items()))

    corners = [{1: a, 2: b, 4: 1} for a, b in product((0, 1), repeat=2)]
    xor_conflicts = [{1: a, 2: b, 3: 1 ^ a ^ b} for a, b in product((0, 1), repeat=2)]
    feasible = brute_right_oracle(cycle_compile([forbid(p) for p in corners + xor_conflicts]))
    for pattern in corners + xor_conflicts:
        assert not feasible(pattern)
        assert all(feasible({j: v for j, v in pattern.items() if j != dropped})
                   for dropped in pattern)

    def extended(x, tag):
        a, b = x & 1, (x >> 1) & 1
        return {1: a, 2: b, 3: a ^ b, 4: tag}

    for tag in (0, 1):
        coverage = []
        for x in range(4):
            w = extended(x, tag)
            assert all(any(w[i] != b for i, b in p.items()) for p in xor_conflicts)
            coverage.append(sum(all(w[i] == b for i, b in p.items()) for p in corners))
            assert feasible(w) == (tag == 0)
        spectrum = [sum(y * (-1)**((x & t).bit_count()) for x, y in enumerate(coverage))
                    for t in range(4)]
        assert spectrum == [4 * tag, 0, 0, 0]
    print('Four native conflict flats cover exactly the pinned bin; four XOR conflicts have empty pullback.')


if __name__ == '__main__':
    check_pullback_cover()
    original, laws = native_source(), genuine_records()
    for Q in (2,4):
        verify_operator(Q)
        print(f'GF(8), Q={Q}: {check_tag_pins(Q)} native tag pins; two disjoint 6/5 laws.')
        for mode in ('planted','unrelated','constant across buckets','blind mean'):
            print(mode,run_table(Q,laws,mode,original))
