"""Price every small signed projection and compare the finite-difference marginals."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb

from check_ten_token_marginals_on_fifty_eight_actual_tension_sites import projection
from thirteen_available_sites_on_the_signed_tension_banks import SmallTension


@lru_cache(None)
def distribution(k):
    if not k:
        return {(): 1}
    law = {}
    for mask in range(1, 1 << k):
        r = mask.bit_count()
        base = k*(k-1)//2
        for x, w in distribution(k-r).items():
            seq = iter(x)
            word = tuple(base+j if mask >> j & 1 else next(seq) for j in range(k))
            assert len(set(word)) == k and word not in law
            law[word] = w*(1 if r % 2 else -1)
    assert sum(law.values()) == 1
    for i in range(k):
        c = Counter()
        for z, v in law.items():
            c[z[:i]+z[i+1:]] += v
        assert {x: y for x, y in c.items() if y} == distribution(k-1)
    return law


def anchors(n, h):
    # Inclusion-exclusion through total degree h. -1 denotes a default.
    for s in range(h+1):
        sign = (-1)**(h-s)*comb(n-s-1, h-s)
        for active in combinations(range(n), s):
            for x, m in distribution(s).items():
                reading = [-1]*n
                for t, d in zip(active, x):
                    reading[t] = d
                yield tuple(reading), sign*m


def incidence_checks():
    # Three local labels. Each observes either one token or a pair at site zero.
    # The two other labels are multipliers on four more tokens.
    volume = 0
    costs = []
    for unary in range(4):
        groups = []
        i = 0
        for j in range(3):
            step = 1 if j < unary else 2
            groups.append(tuple(range(i, i+step)))
            i += step
        n = i+4
        checks = [0]*3
        total = 0
        for slots, w in anchors(n, 4):
            assignment = list(slots[:i])
            used = {v for v in assignment if v >= 0}
            for t in range(unary):
                if assignment[t] < 0:
                    assignment[t] = 10+t
                    used.add(10+t)
            # Match any remaining pair-only defaults to available nonzero sites.
            free = iter(sorted(set(range(1, 13))-used))
            for t in range(unary, i):
                if assignment[t] < 0:
                    assignment[t] = next(free)
            assert len(set(assignment)) == i and max(assignment) < 13
            words = [int(all(slots[t] != 0 for t in group)) for group in groups]
            assert words == [int(all(assignment[t] != 0 for t in group)) for group in groups]
            a, b, c = words
            assert 1-((1-a)+(1-b)+(1-c)) in (0, 1)
            # The exact table equation is 3-2(a+b+c)+ab+ac+bc=0.
            multiplier = int(1 not in slots[i:i+2] and 2 not in slots[i+2:])
            for j, r in enumerate((3, -2*(a+b+c), a*b+a*c+b*c)):
                checks[j] += w*r*multiplier
            total += w
            volume += 1
        assert total == 1 and sum(checks) == 0
        # Direct integration of each degree-four product on at most four
        # tokens after expanding the avoidance indicators as 1-u-v.

        def term(groups):
            result = 0
            for picked in product(*(tuple([(None, d)]+[(t, d) for t in ts]) for ts, d in groups)):
                coords = sorted((t, d) for t, d in picked if t is not None)
                value = distribution(len(coords)).get(tuple(d for _, d in coords), 0)
                result += (-1)**len(coords)*value
            return result

        def expectation(scope):
            return term([(g, 0) for g in scope]+[((i, i+1), 1), ((i+2, i+3), 2)])
        assert checks == [3*expectation(()), -2*sum(expectation((g,)) for g in groups),
                          sum(expectation(pair) for pair in combinations(groups, 2))]
        costs.append(tuple(checks))
    assert any(t[0] for t in costs)
    print("degree-four default terms, separate signed charges", volume, costs)


def freeze_check():
    # At most three sites are made unavailable by six observed tokens.
    # Enumerate all partial occupations of their three queried sites.
    triples = 0
    for pattern in product((-1, 0, 1), repeat=3):
        fixed = {2*i+j: i for i, j in enumerate(pattern) if j >= 0}
        eligible = list(range(3, 13))
        assert len(eligible) == 10
        for rest, w in distribution(3).items():
            d = {**fixed, **{6+t: eligible[a] for t, a in enumerate(rest)}}
            for i, j in enumerate(pattern):
                assert tuple(int(d.get(2*i+k) == i) for k in (0, 1)) == (int(j == 0), int(j == 1))
        triples += 1
    print("frozen observations", triples, "fresh mass", sum(distribution(3).values()))


def original_words():
    edges = ((0, 1), (0, 2), (1, 2))
    for partial, sign in product((False, True), range(2)):
        p = SmallTension(edges, partial, sign, 741+sign)
        witness = p.score(sign, p.honest())
        assert witness == ((62168, 534720, 3867376) if partial else (22727, 180340, 1307834))
        collisions = sum(len(seq)-len(set(map(abs, seq))) for _, seq, _ in p.packets)
        if partial:
            assert collisions > 0
        print("checked satisfying ternaries", partial, sign,
              witness, "within-packet repeats", collisions)
        projection(p, 15)


if __name__ == "__main__":
    incidence_checks()
    freeze_check()
    original_words()
