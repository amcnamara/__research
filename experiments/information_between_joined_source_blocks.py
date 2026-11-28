"""Finite block, prefix, and information controls for the joined-source argument."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, prod

from correlated_bond_information import entropy, information, log_bounds


def project(law, cols):
    out = Counter()
    for word, p in law.items():
        out[tuple(word[i] for i in cols)] += p
    return out


def independent_blocks(law):
    z_mass = project(law, (0,))
    x_mass, y_mass = project(law, (0, 1)), project(law, (0, 2))
    return {(z, x, y): x_mass[z, x]*y_mass[z, y]/z_mass[z,]
            for (z, x) in x_mass for (w, y) in y_mass if w == z and z_mass[z,]}


def conditional_info(law, x, y, given):
    joint = project(law, (*given, x, y))
    left, right = project(law, (*given, x)), project(law, (*given, y))
    base = project(law, given)
    return information((p, p*base[k[:-2]]/(left[k[:-1]]*right[k[:-2]+k[-1:]]))
                       for k, p in joint.items() if p)


def kl(p, q):
    return information((v, v/q[k]) for k, v in p.items() if v)


def mix(p, q, theta):
    return {k: (1-theta)*p.get(k, 0) + theta*q.get(k, 0) for k in p.keys() | q.keys()}


@lru_cache(maxsize=None)
def root_upper(x):
    """Outward dyadic enclosure for each square-root summand."""
    scale = 1 << 64
    n = (x.numerator * scale**2) // x.denominator
    r = isqrt(n)
    exact = r*r*x.denominator == x.numerator*scale**2
    return F(r if exact else r+1, scale)


def normalize(row):
    total = sum(row)
    return [F(v, total) for v in row]


def targets(m):
    words = range(1 << m)
    p = {}
    for z in words:  # z itself specifies the eligible subset
        hidden = F(1+z % 3, 5)
        for x, y in product(words, repeat=2):
            weight = F(0)
            for phase, chance in enumerate((1-hidden, hidden)):
                r = F(phase+1, 3)
                local = []
                for i in range(m):
                    a, b = (x >> i) & 1, (y >> i) & 1
                    if z >> i & 1:
                        # Both conditional means move in the same direction in the two phases.
                        prob = (1-r-F(1, 36), F(1, 36), F(1, 36), r-F(1, 36))[2*a+b]
                    else:
                        prob = (r if a else 1-r) * (r if b else 1-r)
                    local.append(prob)
                weight += chance*prod(local)
            p[z, x, y] = weight / len(words)
    assert sum(p.values()) == 1
    uniform = {k: F(1, len(p)) for k in p}
    return p, mix(uniform, p, F(31, 32))


def reference(m, variant):
    """Block interactions include long runs, parity constraints and deterministic words."""
    words = range(1 << m)
    weights = [0 if variant == 2 and z % 3 == 1 else 1+z % 3 for z in words]
    q = {}
    for z, mass in zip(words, normalize(weights)):
        if not mass:
            continue
        a = [1 + 4*int(x in (0, len(words)-1)) + int(x == z) for x in words]
        b = [1 + (y ^ z).bit_count()**2 for y in words]
        if variant == 1:
            a = [w*int(x.bit_count() % 2 == z % 2) for x, w in enumerate(a)]
            b = [w*int(y in (0, len(words)-1)) for y, w in enumerate(b)]
        if variant == 2:
            b = [int(y == z) for y in words]
        aa, bb = normalize(a), normalize(b)
        for x, y in product(words, repeat=2):
            if aa[x] and bb[y]:
                q[z, x, y] = mass*aa[x]*bb[y]
    assert sum(q.values()) == 1
    return q


def prefix_check(p, q, m):
    """Sum the conditional affinity from the leaves, checking all reachable prefixes."""
    gamma = F(7, 36)
    d = 1-(gamma/3)**2/2  # sqrt(1-(gamma/3)^2) <= d < 1
    checked = absent = 0
    for z in range(1 << m):
        eligible = [i for i in reversed(range(m)) if z >> i & 1]
        order = eligible + [i for i in range(m) if not z >> i & 1]
        cells = {}
        for x, y in product(range(1 << m), repeat=2):
            path = 0
            for i in order:
                path = 4*path + 2*((x >> i) & 1) + ((y >> i) & 1)
            pp, qq = p[z, x, y], q.get((z, x, y), F(0))
            cells[path] = (pp, qq, root_upper(pp*qq))
        for level in reversed(range(m)):
            parents = {}
            for node in range(4**level):
                ps, qs, roots = zip(*(cells[4*node+j] for j in range(4)))
                pt, qt, total = sum(ps), sum(qs), sum(roots)
                parents[node] = pt, qt, total
                if not qt:
                    assert total == 0
                    absent += 1
                    continue
                checked += 1
                assert qs[0]*qs[3] == qs[1]*qs[2]
                if level >= len(eligible):
                    continue
                assert ps[0]*ps[3]-ps[1]*ps[2] >= gamma*pt**2
                tv = sum(abs(v/pt-w/qt) for v, w in zip(ps, qs))/2
                assert tv >= gamma/3
                assert sum(root_upper(v*w/(pt*qt)) for v, w in zip(ps, qs)) <= d
                assert total**2 <= pt*qt*d**(2*(len(eligible)-level))
            cells = parents
    return checked, absent


def crossing(p, q):
    event = {k for k in p.keys() | q.keys() if p.get(k, 0) >= q.get(k, 0)}
    miss = sum(v for k, v in p.items() if k not in event)
    false = sum(v for k, v in q.items() if k in event)
    overlap = F(0)
    for k in p.keys() | q.keys():
        a, b = p.get(k, 0), q.get(k, 0)
        assert min(a, b)**2 <= a*b
        overlap += min(a, b)
    assert miss+false == overlap <= sum(root_upper(v*q.get(k, 0)) for k, v in p.items())
    return event


def dilution(p, pi, theta):
    ref = independent_blocks(pi)
    q = mix(ref, pi, theta)
    for cols in ((0, 1), (0, 2)):
        assert project(q, cols) == project(pi, cols)
    assert independent_blocks(q) == ref
    c = sum(v*v/q[k] for k, v in pi.items())
    assert all(q[k] >= theta*v for k, v in pi.items()) and c <= 1/theta
    event = crossing(p, ref)
    u, v, w = (sum(law[k] for k in event) for law in (q, ref, pi))
    assert u*c >= w*w
    cost = kl(q, ref)
    assert cost == conditional_info(q, 1, 2, (0,))
    active = kl(pi, ref)
    assert cost[1] <= theta*active[0]
    event_kl = information([(u, u/v), (1-u, (1-u)/(1-v))])
    assert cost[0] >= event_kl[1] >= u*(log_bounds(u/v)[1]-1)

    # A shared label holds X on target draws; it is a constant on baseline draws.
    latent = {}
    for (z, x, y), prob in pi.items():
        latent[z, x, y, 0] = (1-theta)*ref[z, x, y]
        latent[z, x, y, 1+x] = theta*prob
    assert project(latent, (0, 1, 2)) == q
    assert conditional_info(latent, 1, 2, (0, 3)) == (0, 0)
    z_masses, zh = project(latent, (0,)), project(latent, (0, 3))
    hidden_entropy = information((a, z_masses[z,]/a) for (z, h), a in zh.items())
    assert hidden_entropy[0] >= cost[1]
    m = (len(z_masses)-1).bit_length()
    assert hidden_entropy[1] <= entropy((theta, 1-theta))[0] + theta*m*log_bounds(F(2))[0]
    lifted = {k: value*pi[k[:3]]/q[k[:3]] for k, value in latent.items()}
    assert project(lifted, (0, 1, 2)) == pi
    loss = kl(pi, q)
    assert kl(lifted, latent) == loss and loss[1] <= log_bounds(c)[0]
    residual = conditional_info(lifted, 1, 2, (0, 3))
    assert residual[1] <= loss[0]
    for site in (1, 2):
        shared = conditional_info(lifted, site, 3, (0,))
        assert shared[0] >= active[1]-loss[0]


def compressed(m, theta):
    """A fair uniform diagonal has an exact exponentially rare likelihood event."""
    size = 1 << m
    v = F(1, size)
    affinity = F(1, 1 << (m//2))
    assert affinity**2 == v
    u = theta + (1-theta)*v
    budget = 1/theta
    ell = log_bounds(1/affinity)
    assert ell[0] >= 16 and budget**4 <= 1/affinity
    assert 1/u <= budget and u >= 1/(2*budget) and v <= affinity
    iq = information([(u, u/v), (1-u, (1-u)/(1-v))])
    assert iq[0] >= u*(log_bounds(u/v)[1]-1) >= ell[1]/(4*budget)
    assert iq[1] <= theta * log_bounds(F(size))[0]
    # On diagonal target draws the posterior reveals X with probability theta/u.
    posterior_info = theta/u * log_bounds(F(size))[0]
    assert posterior_info >= log_bounds(F(size))[1]-log_bounds(budget)[0]
    # The flagged state has one baseline squared coefficient and size equal target ones.
    assert 1-theta >= theta/size
    for k in (1, 1 << (m//2), size//2, size+1):
        tail = theta*(1-F(k-1, size))
        head_bound = F(k, size)
        assert 1-theta + F(k-1, size)*theta + tail == 1
        # sqrt(u) <= sqrt(head_bound) + sqrt(tail), with no radical rounding.
        assert max(0, u-head_bound-tail)**2 <= 4*head_bound*tail


def povm(bases, weight):
    """A four-outcome qubit POVM, mixing two real orthogonal measurement bases."""
    effects = []
    for (u, v), w in zip(bases, (weight, 1-weight)):
        for a, b in ((u, v), (-v, u)):
            scale = w / (a*a+b*b)
            e = scale*a*a, scale*a*b, scale*b*b
            assert e[0]*e[2] == e[1]**2 and e[0]+e[2] < 1
            effects.append(e)
    assert tuple(map(sum, zip(*effects))) == (1, 0, 1)
    return effects


def quantum_control():
    p, _ = targets(2)
    schmidt = ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25))
    refs = ({}, {})
    direct = F(0)
    triangle = F(0)
    average_rank = F(0)
    zeros = negative = 0
    for z, (a, b, c) in enumerate(schmidt):
        s = F(a, c), F(b, c)
        assert sum(v*v for v in s) == 1
        average_rank += sum(s)**2/4
        left = povm(((1, 1), (2, 1)), F(1+z, 6))
        right = povm(((b, -a), (1, 3)), F(2, 7))
        total = F(0)
        for x, y in product(range(4), repeat=2):
            e, f = left[x], right[y]
            local = e[0]*f[0], e[2]*f[2]
            classical = sum(v*v*w for v, w in zip(s, local))
            interference = 2*s[0]*s[1]*e[1]*f[1]
            born = classical + interference
            assert born >= 0
            # Squared local triangle inequality, valid for both interference signs.
            assert interference**2 <= 4*(s[0]*s[1])**2*local[0]*local[1]
            total += born
            zeros += born == 0 and classical > 0
            negative += interference < 0
            atom = z, x, y
            direct += root_upper(p[atom]*born/4)
            for j in range(2):
                refs[j][atom] = local[j]/4
                lower = max(0, root_upper(p[atom]*local[j]/4)-F(1, 1 << 64))
                triangle += s[j]*lower
        assert total == 1
    for q in refs:
        prefix_check(p, q, 2)
    assert direct <= triangle and 1 < average_rank <= 2 and zeros >= 4
    return zeros, negative


if __name__ == "__main__":
    legal = absent = runs = interpolations = 0
    for m in (2, 3):
        p, pi = targets(m)
        for q in [*(reference(m, v) for v in range(3)), independent_blocks(pi)]:
            a, b = prefix_check(p, q, m)
            legal += a
            absent += b
            crossing(p, q)
            runs += 1
        for theta in (F(1, 8), F(1, 3), F(3, 4)):
            dilution(p, pi, theta)
            interpolations += 1
    repeated = 0
    for m, theta in product((48, 64, 96), (F(1, 2), F(1, 8), F(1, 32))):
        compressed(m, theta)
        repeated += 1
    zeros, negative = quantum_control()
    print(f"{runs} block-reference comparisons with {legal} reachable and {absent} zero-mass prefixes.")
    print(f"{interpolations} exact interpolations and posterior lifts; "
          f"{repeated} compressed diagonal information and moment controls, "
          f"with {4*repeated} exact Schmidt tail checks.")
    print(f"64 signed two-qubit POVM outcome pairs, {negative} with destructive interference "
          f"and {zeros} with exact cancellation.")
