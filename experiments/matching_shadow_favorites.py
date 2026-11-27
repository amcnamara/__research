"""Exhaustive controls for readout from weighted, componentwise completed stars."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb, factorial, prod
from random import Random


def pairing_counts():
    @cache
    def outcomes(mask):
        if not mask:
            return {(0, 0): 1}
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        ans = Counter()
        for (cross, private), count in outcomes(rest).items():
            ans[cross, private + (i >= 4)] += count
        for j in range(i+1, 14):
            if not rest & (1 << j):
                continue
            for (cross, private), count in outcomes(rest ^ (1 << j)).items():
                ans[cross + (i < 4 <= j), private + (i >= 4)] += count
        return ans

    distribution = outcomes((1 << 14)-1)
    assert min(k for _, k in distribution) == 3
    assert sum(distribution.values()) == 2390480
    for cross in range(5):
        n = 10-cross
        i_count = sum(factorial(4-cross)//(factorial(4-cross-2*j)*2**j*factorial(j))
                      for j in range((4-cross)//2+1))
        for j in range(n//2+1):
            expected = (comb(10, cross)*comb(4, cross)*factorial(cross)*i_count
                        *factorial(n)//(factorial(n-2*j)*2**j*factorial(j)))
            assert distribution[cross, n-j] == expected
    return sum(distribution.values()), min(k for _, k in distribution)


def edge(a, b):
    return tuple(sorted((a, b)))


def star_matchings(leaves):
    """Enumerate every optimal optional placement and its own triangle-tree completion."""
    factors = [(0, 1+2*j, 2+2*j) for j in range(leaves)]
    nvar = 1+2*leaves
    for v in range(nvar):
        if sum(v in f for f in factors) == 1:
            factors.append((v,))
    slots = [[f"s{j}.{k}" for k in range(len(f))] for j, f in enumerate(factors)]
    ports = {(j, v): f"p{j}.{v}" for j, f in enumerate(factors) for v in f}
    allslots = [s for block in slots for s in block]
    root_bits = set()
    data = []
    for word in range(1 << nvar):
        placement = []
        for j, f in enumerate(factors):
            active = [v for v in f if (word >> v) & 1]
            choices = []
            for chosen in permutations(slots[j], len(active)):
                if j < leaves and slots[j][0] not in chosen:
                    continue
                choices.append(tuple(edge(ports[j, v], s) for v, s in zip(active, chosen)))
            placement.append(choices)
        for injection in product(*placement):
            chosen = {e for local in injection for e in local}
            for v in range(nvar):
                if not ((word >> v) & 1):
                    chosen.add(edge(*(ports[j, v] for j, f in enumerate(factors) if v in f)))
            used = {s for e in chosen for s in e}
            vertices = set(allslots) | set(ports.values())

            def triangle(items, path):
                a, b, root = [f"t{path}.{k}" for k in range(3)]
                vertices.update((a, b, root))
                down = []
                middle = len(items)//2
                for sub, port, name in ((items[:middle], a, "L"), (items[middle:], b, "R")):
                    if len(sub) == 1:
                        child, bit = sub[0], sub[0] not in used
                    else:
                        child, bit = triangle(sub, path+name)
                    if bit:
                        chosen.add(edge(port, child))
                    down.append(bit)
                up = not (down[0] ^ down[1])
                internal = [p for p, occupied in zip((a, b, root), (*down, up)) if not occupied]
                if internal:
                    assert len(internal) == 2
                    chosen.add(edge(*internal))
                return root, up

            root, up = triangle(allslots, "T")
            root_bits.add(up)
            if up:
                vertices.add("root-leaf")
                chosen.add(edge(root, "root-leaf"))
            degrees = Counter(v for e in chosen for v in e)
            assert set(degrees) == vertices and set(degrees.values()) == {1}
            data.append((word, frozenset(chosen)))
    assert len(root_bits) == 1 and len({matching for _, matching in data}) == len(data)
    assert (sum(not (w & 1) for w, _ in data), sum(w & 1 for w, _ in data)) == (6**leaves, 15**leaves)
    index = {e: i for i, e in enumerate(sorted(set.union(*(set(m) for _, m in data))))}
    return [(w, sum(1 << index[e] for e in m)) for w, m in data], len(index), nvar


def weighted_states(star, seed, unary=(1, 1)):
    atoms, nedge, nvar = star
    rng = Random(seed)
    # This includes the triangle-tree completion edges, in this component alone.
    activity = [rng.randint(1, 5) for _ in range(nedge)]
    states = []
    for word, mask in atoms:
        weight = unary[word & 1]*prod(a for i, a in enumerate(activity) if mask & (1 << i))
        states.append((word | (mask << nvar), word & 1, weight))
    return states


def favored(states, bias=Fraction(0)):
    total = sum(w for _, _, w in states)
    p = Fraction(sum(w for _, z, w in states if z), total)
    assert abs(bias) <= Fraction(1, 16)
    f = int(p+bias > Fraction(1, 2))
    unfavored = 1-p if f else p
    assert unfavored <= Fraction(9, 16)
    return f, unfavored


def latent_check(states, bias):
    f, q = favored(states, bias)
    qstar = Fraction(9, 16)
    total = sum(w for _, _, w in states)
    zsum = [sum(w for _, z, w in states if z == b) for b in range(2)]
    result = Counter()
    pair_count = 0
    for mask, z, w in states:
        if z != f:
            continue
        for bad, u, v in states:
            if u == f:
                continue
            prior = Fraction(w, zsum[f])*Fraction(v, zsum[1-f])
            deterministic = prior*(1-q/qstar)
            random = prior*q/qstar
            assert deterministic >= 0
            result[mask] += deterministic + random*(1-qstar)
            result[bad] += random*qstar
            pair_count += 1
    assert all(result[mask] == Fraction(w, total) for mask, _, w in states)
    return pair_count


def pinned_tail(stars):
    rng = Random(9051)
    n = 14
    sources = []
    for j in range(n):
        states = weighted_states(stars[j % 2], j+100, (17, 1) if j % 3 else (1, 17))
        f, _ = favored(states, Fraction((-1)**j, 16))
        sources.append((states, f))
    checked, nonvacuous = 0, 0
    for h in range(4):
        dp = {(0, 0): 1}
        for states, f in sources:
            width = max(mask.bit_length() for mask, _, _ in states)
            pins = [rng.getrandbits(width) for _ in range(h)]
            local = Counter()
            for mask, z, wt in states:
                evidence = sum(((mask & row).bit_count() % 2) << i for i, row in enumerate(pins))
                local[evidence, int(z != f)] += wt
            nxt = defaultdict(int)
            for (a, hits), w in dp.items():
                for (b, more), v in local.items():
                    nxt[a ^ b, hits+more] += w*v
            dp = nxt
        for syn in range(1 << h):
            total = sum(dp[syn, j] for j in range(n+1))
            if not total:
                continue
            for s in range(n+1):
                mass = Fraction(sum(dp[syn, j] for j in range(n-s, n+1)), total)
                bound = Fraction(16, 7)**h * 2**s * Fraction(25, 32)**n
                assert mass <= bound
                checked += 1
                nonvacuous += bound < 1
    rare_states = weighted_states(stars[0], 7, (1 << 120, 1))
    f, q = favored(rare_states)
    assert f == 0 and q < Fraction(1, 1 << 100)
    assert all((mask & 1) == z for mask, z, _ in rare_states)
    return checked, nonvacuous


def biased_affine_evidence():
    n = 4
    controls = 0
    for h in range(4):
        for rows in product(range(1 << n), repeat=h):
            evidence = Counter()
            for w in range(1 << n):
                syn = sum(((row & w).bit_count() % 2) << i for i, row in enumerate(rows))
                evidence[syn] += 9**w.bit_count()*7**(n-w.bit_count())
            rank = len(evidence).bit_length()-1
            for weight in evidence.values():
                assert Fraction(weight, 16**n) >= Fraction(7, 16)**rank
                controls += 1
    return controls


def ring(bits):
    if len(bits) == 2:
        return int(bits[0] != bits[1])
    return sum(x != y for x, y in zip(bits, bits[1:]+bits[:1]))


def rounding():
    # One doubled old proper (a OR not b OR c), four (a,p,d) forbidden
    # equality corners, two (p OR u_j OR v_j) leaves. The selected p is a
    # leaf occurrence; allowing even inconsistent selected partners is stronger.
    corners = [(i, 1-i, z) for i in range(2) for z in range(2)]
    jcost = 6
    bitwords = list(product(range(2), repeat=2))
    six = list(product(range(2), repeat=6))
    four = list(product(range(2), repeat=4))
    minimum = None
    # For each a-vector subtract the old loss after rounding and minimize over
    # all four b,c copies. For the private satellites a passing extension always exists.
    old = {}
    for a in six:
        old[a] = min(sum(int(not a[i] and b[i] and not c[i]) for i in range(2))
                     + jcost*(ring(b)+ring(c)) - 2*int(not a[0] and b[0] and not c[0])
                     for b, c in product(bitwords, repeat=2))
    guesses = {}
    for aa, pp in product(four, repeat=2):
        guesses[aa, pp] = min(jcost*ring(ds) + sum((aa[i], pp[i], ds[i]) == corners[i]
                              for i in range(4)) for ds in four)
    for a, p in product(six, repeat=2):
        delta = (old[a] + guesses[a[2:], p[:4]] + jcost*(ring(a)+ring(p))
                 - (a[0] != p[4]))
        assert delta >= 0
        minimum = delta if minimum is None else min(minimum, delta)
    assert minimum == 0
    return 1 << (6+6+4+4+4), minimum


if __name__ == "__main__":
    print("p-copy partial pairings, smallest private group count", pairing_counts())
    stars = [star_matchings(s) for s in (1, 2)]
    print("actual completed optimal matchings per private star", [len(a) for a, _, _ in stars])
    latent = sum(latent_check(weighted_states(star, seed, (3, 1) if seed else (1, 5)),
                              Fraction((-1)**seed, 16))
                 for star, seed in product(stars, range(3)))
    print("weighted good/bad matching pairs in exact latent decompositions", latent)
    print("affine evidence masses and 14-module tail controls (total, nonvacuous)",
          biased_affine_evidence(), pinned_tail(stars))
    print("physical split words covered by pointwise rounding and minimum margin", rounding())
