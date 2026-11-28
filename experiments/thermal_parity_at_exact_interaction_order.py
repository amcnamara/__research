"""Exact conflict-graph, selector-odds, field-removal and parity-lift controls."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt
from random import Random


def loss(word, rows):
    return sum(len({(word >> (abs(l)-1) & 1) ^ (l < 0) for l in row}) == 1 for row in rows)


def labels(rows):
    vertices = []
    for j, row in enumerate(rows):
        sites = [abs(l)-1 for l in row]
        mask = sum(1 << i for i in sites)
        for bits in product(range(2), repeat=3):
            x = sum(b << i for i, b in zip(sites, bits))
            if not loss(x, [row]):
                vertices.append((j, mask, x))
    assert len(vertices) == 6*len(rows)
    return vertices


def independence(rows):
    v = labels(rows)
    adjacency = [0]*len(v)
    for i, (c, m, x) in enumerate(v):
        for j, (d, n, y) in enumerate(v[:i]):
            if c == d or (m & n & (x ^ y)):
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i

    @lru_cache(None)
    def solve(available):
        if not available:
            return 0
        i = max((j for j in range(len(v)) if available >> j & 1),
                key=lambda j: (available & adjacency[j]).bit_count())
        rest = available ^ (1 << i)
        return max(solve(rest), 1+solve(rest & ~adjacency[i]))

    return solve((1 << len(v))-1)


def conflict_controls(rng):
    for n in range(3, 7):
        for _ in range(8):
            rows = [tuple(rng.choice((-1, 1))*(i+1) for i in rng.sample(range(n), 3))
                    for _ in range(rng.randrange(2, 7))]
            alpha = independence(rows)
            assert alpha == len(rows)-min(loss(x, rows) for x in range(1 << n))


def homogeneous_references(rows, active_answer):
    # Every local assignment labels all three original variables in this
    # control. The physical conflict graph is therefore complete multipartite
    # with one part per full satisfying-pattern label. Sum its real weights.
    r, q, j, coupling = 384, 336, 180, 5000
    m = len(rows)
    assert m == 4
    ay, bs = Q(4, 3)**r, Q(4, 3)**q
    assert ay/bs > 2**16 and bs**4 / ay**3 > 2**64 and 2**j / ay > 2**16
    groups = defaultdict(list)
    for c, _, bits in labels(rows):
        groups[bits].append(c)
    assert max(map(len, groups.values())) == independence(rows) == (4 if active_answer else 3)

    @lru_cache(None)
    def group_sum(shape):
        # Count assignments by number selected and total number of raw
        # conflicts plus passive locks. Different groups conflict completely.
        table = {(0, 0): 1}
        for a, p in shape:
            following = Counter()
            for (old, bad), count in table.items():
                for active, passive in product(range(a+1), range(p+1)):
                    new = active+passive
                    following[old+new, bad+passive+old*new] += count*comb(a, active)*comb(p, passive)
            table = following
        n = 6*m
        assert sum(table.values()) == 1 << n
        numer = [ay.numerator**t*ay.denominator**(n-t) for t in range(n+1)]
        cap = comb(n, 2)+n
        return sum((count*numer[t]) << (j*(cap-bad)) for (t,bad),count in table.items())

    # Nonloop edges of the actual side-two square expander (multiplicities retained).
    expander = [(x, x^b) for x in range(4) for b in (1, 2)]
    partition = []
    for s in range(1 << m):
        shape = tuple(sorted((sum(s >> c & 1 for c in clauses), sum(1-(s >> c & 1) for c in clauses))
                             for clauses in groups.values()))
        z = group_sum(shape)
        z *= bs.numerator**(m-s.bit_count()) * bs.denominator**s.bit_count()
        cut = sum((s >> u ^ s >> v) & 1 for u, v in expander)
        partition.append(z << (coupling*(len(expander)-cut)))
    z0, z1 = partition[0], partition[-1]
    assert (z1 if active_answer else z0) > (1 << (9*m))*(z0 if active_answer else z1)
    total = sum(partition)
    for i in range(m):
        wrong_named = sum(z for s, z in enumerate(partition) if bool(s >> i & 1) != active_answer)
        assert (wrong_named << 50) < total
    # Bound the same marked pair on the full two-expander model in this
    # FGLSS fixture, where summing the thousands of added references directly
    # would be infeasible. The exact selector-sector computation gives the
    # homogeneous wrong-majority mass. Use the declared expansion h0=2/5.
    named_majority = lambda s: int(2*s.bit_count()+(s & 1) > m)
    wrong = sum(z for s, z in enumerate(partition) if named_majority(s) != active_answer)
    conflicts = comb(6*m, 2) - sum(comb(len(clause_group), 2) for clause_group in groups.values())
    used_refs = conflicts + 6*m + 6*m*r + m*q
    ref_count = (1+isqrt(used_refs-1))**2
    b_reference = 2*1000//5 - j
    b_selector = 2*coupling//5 - 6*j-q
    eps_ref = Q(1, 1 << b_reference)
    eps_sel = Q(1, 1 << b_selector)
    # (1+r)^N <= 1/(1-Nr) when Nr<1, by the binomial expansion.
    assert ref_count*eps_ref < 1
    named_error_bound = (Q(wrong, total)/(1-ref_count*eps_ref)
                         + eps_sel/(1-64*eps_sel) + eps_ref/(1-64*eps_ref))
    assert named_error_bound < Q(1, 1 << 48)
    # At most three reference-gauged pairs per old term, plus degree-eight
    # expander edges. A finite-volume wall tilt with this epsilon distorts
    # either fixture's actual named-pair error by less than two.
    max_pairs = 3*used_refs + 4*(ref_count+m)
    epsilon = Q(1, 1 << 18)
    assert epsilon*max_pairs <= 1 and 2*named_error_bound < Q(1, 1 << 47)
    return max(map(len, groups.values()))


def direct_gauge_control():
    # Absolute logical bits: two selectors 0,1; selection 2; reward 3.
    # Four separate references. The first term has the named lock coupling.
    terms = [(0, 2, lambda s,y: 5*(1-s)*y), (1, 2, lambda s,y: 5*(1-s)*y),
             (2, 3, lambda y,h: 3*(1-y)*h), (0, 3, lambda s,h: 3*s*h)]
    all_refs = tuple(combinations(range(4), 2))
    ls, lr = 50, 20
    rs, rr = Q(1, 1 << (ls-8)), Q(1, 1 << (2*lr-5))
    n = 8
    pair_terms = Counter()
    constant = 0
    for t, (i, j, fun) in enumerate(terms, start=4):
        coef = [sum(fun(a,b)*(-1)**(((mask & 1)*a) ^ ((mask >> 1)*b)) for a,b in product(range(2), repeat=2))
                for mask in range(4)]
        constant += coef[0]
        for key, v in zip(((i,t),(j,t),tuple(sorted((i,j)))), coef[1:]):
            pair_terms[key] += v
        for a, b, ref in product(range(2), repeat=3):
            assert 4*fun(a ^ ref,b ^ ref) == (coef[0]+coef[1]*(-1)**(a ^ ref)
                                               +coef[2]*(-1)**(b ^ ref)+coef[3]*(-1)**(a ^ b))
    for i, j, strength in [(0, 1, ls)]+[(4+a, 4+b, lr) for a,b in all_refs]:
        constant += 2*strength
        pair_terms[i,j] -= 2*strength
    assert pair_terms[0,4] != 0

    raw = {}
    for x in range(1 << n):
        bit = lambda i: x >> i & 1
        h = sum(fun(bit(i) ^ bit(t), bit(j) ^ bit(t)) for t,(i,j,fun) in enumerate(terms, start=4))
        h += ls*(bit(0) ^ bit(1)) + lr*sum(bit(4+i)^bit(4+j) for i,j in all_refs)
        assert 4*h == constant + sum(v*(-1)**(bit(i)^bit(j)) for (i,j), v in pair_terms.items())
        raw[x] = h
    assert raw[0] == min(raw.values()) == 0
    cap = max(raw.values())
    z = [1 << (cap-raw[x]) for x in range(1 << n)]
    total = sum(z)
    assert all(v == z[x ^ 255] for x,v in enumerate(z))
    named_ref_defect = named_sel_defect = 0
    for data in range(16):
        aggregates = Counter()
        for r in range(16):
            x = data | r << 4
            maj = int(2*r.bit_count() + (r & 1) > 4)  # anchor 0 sets ties
            count = (r ^ (15*maj)).bit_count()
            aligned = data | (15*maj << 4)
            assert raw[x]-raw[aligned] >= (2*lr-5)*count
            aggregates[maj] += z[x]
            named_ref_defect += z[x] * ((r >> 1 & 1) != maj)
            named_sel_defect += z[x] * ((data & 1) != (data >> 1 & 1))
        for maj in (0,1):
            homogeneous = z[data | (15*maj << 4)]
            assert 1 <= Q(aggregates[maj], homogeneous) <= (1+rr)**4
    assert Q(named_ref_defect,total) <= rr/(1-9*rr)
    assert Q(named_sel_defect,total) <= rs/(1-rs)
    named = sum(v*(-1)**((x ^ x >> 4) & 1) for x,v in enumerate(z))
    assert named and all(sum(v*(-1)**(x >> i & 1) for x,v in enumerate(z)) == 0 for i in range(n))
    return z, Q(named,total)


def lift_four(z, marked):
    n = (len(z)-1).bit_length()
    weights = []
    for x in range(1 << (2*n)):
        projected = sum(((x >> (2*i) ^ x >> (2*i+1)) & 1) << i for i in range(n))
        weights.append(z[projected])
    assert sum(weights) == (1 << n)*sum(z)
    width = 1
    while width < len(weights):
        for s in range(0, len(weights), width*2):
            for i in range(s,s+width):
                a, b = weights[i], weights[i+width]
                weights[i], weights[i+width] = a+b,a-b
        width *= 2
    checks = 0
    for mask, wt in enumerate(weights):
        if 0 < mask.bit_count() < 4:
            assert wt == 0
            checks += 1
    assert Q(weights[3 | (3 << 8)], weights[0]) == marked
    return checks


def reentrant_control():
    # With reference spin fixed positive, a is the marked selector and b is
    # the other marked spin, held near the reference by the coupling L. A
    # reward h is free when a=1. In absolute signs the following nonnegative
    # energy is field-free, with a ferromagnetic direct a--b edge.
    m, j, strong, denominator = 12, 6, 18, 64
    ref, a_site, b_site = 0, 1, 2
    rewards = range(3, 3+m)
    edges = [(ref, a_site), (ref, b_site), (a_site, b_site)]
    edges += [(endpoint, t) for t in rewards for endpoint in (ref, a_site)]
    levels = [Counter(), Counter()]
    ground = []
    for word in range(1 << (m+3)):
        bit = lambda v: (word >> v & 1) ^ (word & 1)
        a, b = bit(a_site), bit(b_site)
        ell = sum(map(bit, rewards))
        bare = j*(1-a)*ell + strong*b + (a ^ b)
        cut = [i for i, (u,v) in enumerate(edges) if bit(u) != bit(v)]
        wall = a+b+(a ^ b)+ell+(m-ell if a else ell)
        assert len(cut) == wall
        energy = denominator*bare + wall
        assert energy >= wall
        # Perturb each absolute pair coefficient by a signed amount at
        # most epsilon/4. Relative cost changes by -2 delta per cut edge.
        # Work in units of epsilon/2, so a perturbed cut costs at least 1.
        perturbed = 2*energy - sum((1, -1, 0)[i % 3] for i in cut)
        assert perturbed >= wall
        if not energy:
            ground.append(word)
        levels[a ^ b][energy] += 1
    assert ground == [0, (1 << (m+3))-1]
    # Direct evaluation for exp(-beta/64)=numer/denom via integer weights.
    def corr(numer, denom):
        cap = max(max(g) for g in levels)
        masses = [sum(count*numer**e*denom**(cap-e) for e, count in hist.items()) for hist in levels]
        return Q(masses[0]-masses[1], sum(masses))
    high_temperature = corr(1 << 20, (1 << 20)+1)
    cold = corr(1, 2)
    assert high_temperature > 0 and cold > Q(99, 100)
    # beta=log 2 has irrational t. Bound the exact rational bare odds at
    # this beta and use the uniform tilt 2^((3+2m)/64)<2 on all words.
    same = different = 0
    cap = j*m + strong + 1
    for a, b in product(range(2), repeat=2):
        for ell in range(m+1):
            mass = comb(m, ell) << (cap-j*(1-a)*ell-strong*b-(a ^ b))
            if a == b:
                same += mass
            else:
                different += mass
    assert len(edges) < denominator
    upper_agreement = 2*Q(same, same+different)
    assert 2*upper_agreement-1 < -Q(9,10)
    return high_temperature, 2*upper_agreement-1, cold


def main():
    conflict_controls(Random(439221))
    yes = [(1,2,3)]*4
    no = [(1,2,3), (-1,2,3), (1,-2,3), (1,2,-3)]
    ya = homogeneous_references(yes, True)
    na = homogeneous_references(no, False)
    z, marked = direct_gauge_control()
    chars = lift_four(z, marked)
    hot, middle_bound, cold = reentrant_control()
    print(f"32 conflict graph MIS controls; matching-size thermal alpha={ya},{na}; "
          "exact homogeneous-reference selector errors <2^-50, full named-pair bounds <2^-48.")
    print(f"Positive-hot / negative-middle / positive-cold: {float(hot):.7f}, "
          f"middle <= {float(middle_bound):.6f}, {float(cold):.7f}; "
          "all 32768 words meet the perturbed wall bound and two uniform base ground words remain.")
    print(f"All 256 gauge energies and all 65,536 lift weights checked; "
          f"{chars} low-order sign coefficients vanish; preserved named mean={float(marked):.5f}.")


if __name__ == "__main__":
    main()


def check_marked_edge_series():
    # An isolated ferromagnetic edge has correlation u. Give its complement
    # several long, disjoint paths, each with negative sign product.
    from fractions import Fraction
    from math import comb
    for length in range(3, 9):
        paths = 9
        numerator = [0] * (paths*length+2)
        denominator = [0] * len(numerator)
        # (u D + N)/(D + u N), where N/D is the parallel-path correlation.
        for j in range(paths+1):
            weight = comb(paths, j)*(-1)**j
            degree = j*length
            if j % 2:
                numerator[degree] += weight
                denominator[degree+1] += weight
            else:
                numerator[degree+1] += weight
                denominator[degree] += weight
        assert denominator[0] == 1
        residual = [numerator[d]-(denominator[d-1] if d else 0) for d in range(length+1)]
        assert residual == [0]*length+[-paths]
        u = Fraction(9, 10)
        value = sum(c*u**i for i, c in enumerate(numerator))/sum(c*u**i for i, c in enumerate(denominator))
        assert value < -Fraction(9, 10)
    print('Six marked-edge expansions agree with the isolated edge through distance minus one.')


if __name__ == '__main__':
    check_marked_edge_series()
