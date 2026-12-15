"""Exact planted and ordinary probabilities. A small enumerating filter
is used only to check the reduction, never as an efficient algorithm.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil, log2, prod


def parity(a):
    return a.bit_count() & 1


def kernels(n, H):
    # Each partition of the seed space is obtained by a random list
    # of binary rows. Retain multiplicity, including every zero row.
    N = 1 << n
    d = {tuple(range(N)): 1}
    for k in range(H + 1):
        assert sum(d.values()) == N**k
        yield d
        nxt = Counter()
        for U, w in d.items():
            for j in range(N):
                nxt[tuple(v for v in U if not parity(j & v))] += w
        d = nxt


def law(D, U, S):
    # D tries a fixed list of seeds in priority order.
    winner = {}
    for x in D:
        if x in S:
            winner.setdefault(min(x ^ v for v in U), x)
    for x in S:
        c = min(x ^ v for v in U)
        dirty = any(v and (x ^ v in S) for v in U)
        yield x, winner.get(c) == x, dirty


def check_search():
    n = 4
    d = 4
    H = n + d
    B = 1024
    laws = list(kernels(n, H))
    records = 0
    fibers = ({7}, {0, 3, 9}, {2, 6, 10, 14}, {1, 4, 5, 8, 11, 12, 13, 15})
    order = (1, 7, 0, 4, 14, 5, 12, 10, 6, 15, 13, 2, 9, 3, 8, 11)
    assert sorted(set().union(*fibers)) == list(range(16))
    for S in fibers:
        m = len(S)
        safe = ceil(log2(m)) + d
        end = None
        worst_dirty = 0
        worst_posterior = 0
        for t in range(17):
            D = order[:t]
            recover = {}
            dirtymiss = {}
            ordinary = []
            for k, dist in enumerate(laws):
                count = defaultdict(int)
                amb = defaultdict(int)
                good = 0
                for U, w in dist.items():
                    good += w * len({min(x ^ v for v in U) for x in D if x in S})
                    for x, hit, dirty in law(D, U, S):
                        count[x] += w * hit
                        amb[x] += w * (dirty and not hit)
                s = F(good, (1 << k) * (16**k))
                ordinary.append(float(s))
                h = F(sum(count.values()), m * 16**k)
                assert h == s * 2**k / m
                if good:
                    tv = sum(abs(F(count[x], good) - F(1, m)) for x in S) / 2
                    assert tv <= 1 - h
                    worst_posterior = max(worst_posterior, float(tv))
                for x in S:
                    recover[x, k] = count[x] / (16**k)
                    dirtymiss[x, k] = amb[x] / (16**k)
                    records += 1
            # Probe floor b = highest successful width, with default 0.
            higher = 1.0
            weights = {}
            for k in reversed(range(H + 1)):
                empty = (1 - ordinary[k]) ** B if k else 0.0
                weights[k] = higher * (1 - empty)
                higher *= empty
            assert abs(sum(weights.values()) - 1) < 1e-12
            first = 0.0
            error = 0.0
            for x in S:
                for b, w in weights.items():
                    left = w / m
                    for k in reversed(range(b, H + 1)):
                        first += left * (1 - recover[x, k])
                        error += left * dirtymiss[x, k]
                        left *= recover[x, k]
            assert error <= 2 ** (1 - d) + 2 ** (d + 1) / (B + 1)
            assert (
                sum(weights[b] * sum(1 - recover[x, b] for x in S) / m for b in weights)
                <= first + 1e-12
            )
            worst_dirty = max(worst_dirty, error)
            end = first
        print(
            "fibre, safety, worst dirty, worst conditional TV, terminal misses",
            m,
            safe,
            round(worst_dirty, 9),
            round(worst_posterior, 9),
            round(end, 9),
        )
    print("kernel counts, checks", list(map(len, laws)), records)


FORMS = (1, 2, 4, 3, 5, 6)


def steps(a, b):
    diff = a ^ b
    pivot = diff & -diff
    facts = [
        1 << i if not (1 << i) & diff else (1 << i) | pivot
        for i in range(3)
        if (1 << i) != pivot
    ]
    return tuple((e, 1 - parity(e & a)) for e in facts)


def prune(slots):
    # Slot (i,c) holds a tuple of satisfying seeds. A full word
    # consists of the tag and all six selected register values.
    # Lex first at count two. Outside it use a deliberately
    # nonmonotone test depending on which slots are empty.
    many = {}
    first = {}
    for t in range(8):
        choices = [slots[i, parity(i & t)] for i in FORMS]
        if all(choices):
            many[t] = prod(map(len, choices))
            first[t] = (t,) + tuple(min(c) for c in choices)
    if sum(many.values()) == 2:
        return {min(first.values())}
    if not first or sum(not s for s in slots.values()) == 1:
        return set()
    return {first[t] for t in first if t in (0, 5)}


def stepvalue(rest, where, region, ys):
    curr = {**rest, where: ys}
    return int(len(prune(curr) & region) == 1)


def detector(a, b, i):
    pin = steps(a, b)
    where = pin[i]
    # Unused witnesses are training constants. Earlier marked
    # slots are inconsistent. The tested one has no supplied seed.
    rest = {
        (e, c): ((3 * e + c) & 7,) for e in FORMS for c in (0, 1) if (e, c) != where
    }
    for v in pin[:i]:
        rest[v] = ()
    region = {(t,) + tuple(rest[e, parity(t & e)][0] for e in FORMS) for t in (a, b)}
    return rest, where, region


def train_tiny():
    # All possible nonempty hash buckets on this irregular source.
    fibers = ({0}, {3, 5}, {1, 2, 4, 6, 7})
    probs = set()
    for S in fibers:
        for U in list(kernels(3, 3))[-1]:
            for x in S:
                probs.add(tuple(sorted({x ^ v for v in U} & S)))
    checks = neg = pos = hits = 0
    for S in sorted(probs):
        rewards = []
        for a, b in combinations(range(8), 2):
            path = []
            for i in range(2):
                plan = detector(a, b, i)
                # This lookup uses each polarity of a circuit testing
                # one parity, without a designated seed at that slot.
                trials = {
                    (r, c): stepvalue(*plan, tuple(x for x in S if parity(r & x) == c))
                    for r in range(8)
                    for c in (0, 1)
                }
                coeff = [
                    sum(
                        (trials[r, 1] - trials[r, 0]) * (-1) ** parity(x & r)
                        for r in range(8)
                    )
                    for x in range(8)
                ]
                listed = [x for x, v in enumerate(coeff) if v >= 2 and x in S]
                hits += bool(listed)
                if len(S) == 1:
                    j = S[0]
                    gap = stepvalue(*plan, ()) - stepvalue(*plan, S)
                    assert coeff[j] == 8 * gap
                    path.append(gap)
                    neg += gap < 0
                    pos += gap > 0
                checks += len(trials)
            if len(S) == 1:
                assert sum(path) == 1 - int(len({a, b} & {0, 5}) == 1)
                rewards.extend(path)
        if len(S) == 1:
            assert sum(rewards) == 16
    print(
        "parity candidates, calls, negative and positive steps, nonempty lists",
        len(probs),
        checks,
        neg,
        pos,
        hits,
    )
    assert neg and pos and hits


def learning():
    # The toy pruner can read a full truth table on 3-bit seeds.
    # Compile the saved learners on all compatible cells once. At
    # application time they receive only the cell test, never the plant.
    from random import Random

    rng = Random(1838)
    S = (1, 0, 1, 2, 2, 2, 2, 2)
    cells = {
        tuple(j for j, y in enumerate(S) if y == z and x ^ j in U)
        for x, z in enumerate(S)
        for U in list(kernels(3, 3))[-1]
    }
    size = Counter(S)
    D = {(): None, **dict.fromkeys(cells)}
    H, B = 7, 64

    def trial(y, k, x=None):
        rows = [rng.randrange(8) for _ in range(k)]

        def syndrome(j):
            return sum(parity(j & a) << r for r, a in enumerate(rows))

        label = syndrome(x) if x is not None else rng.randrange(1 << k)
        C = tuple(j for j, z in enumerate(S) if y == z and syndrome(j) == label)
        return C, D[C]

    def sample():
        x = rng.randrange(8)
        y = S[x]
        b = max(
            (
                k
                for k in range(H, 0, -1)
                if any(trial(y, k)[1] is not None for _ in range(B))
            ),
            default=0,
        )
        for k in reversed(range(b, H + 1)):
            C, w = trial(y, k, x)
            if w != x:
                return C, x
        return None

    def potential():
        return sum(
            F(
                count
                * sum(
                    D[tuple(j for j, z in enumerate(S) if z == y and x ^ j in U)] == x
                    for x, y in enumerate(S)
                ),
                8 ** (k + 1),
            )
            for k, law in enumerate(kernels(3, H))
            for U, count in law.items()
        )

    old = potential()
    states = [old]
    for loop in range(100):
        a, b = rng.sample(range(8), 2)
        i = rng.randrange(2)
        pin = steps(a, b)
        where = pin[i]
        rest, known = {}, {}
        for e in FORMS:
            for c in (0, 1):
                if (e, c) == where:
                    continue
                record = next(
                    (z for _ in range(16) if (z := sample()) is not None), None
                )
                if record is None:
                    break
                C, x = record
                known[e, c] = x
                r = rng.randrange(8)
                bit = parity(r & x) ^ int((e, c) in pin[:i])
                rest[e, c] = tuple(z for z in C if parity(r & z) == bit)
            else:
                continue
            break
        if len(rest) != 11:
            continue
        region = {(t,) + tuple(known[e, parity(t & e)] for e in FORMS) for t in (a, b)}
        for C in sorted(cells):
            if D[C] is not None:
                continue
            coeff = [0] * 8
            for r in range(8):
                scores = [
                    stepvalue(
                        rest, where, region, tuple(j for j in C if parity(j & r) == c)
                    )
                    for c in (0, 1)
                ]
                for j in range(8):
                    coeff[j] += (scores[1] - scores[0]) * (-1) ** parity(j & r)
            for j, v in enumerate(coeff):
                if v >= 2 and j in C:
                    D[C] = j
                    break
        new = potential()
        assert new >= old
        if new > old:
            states.append(new)
        old = new
        if all(D[(x,)] == x for x in range(8)):
            break
    assert all(D[(x,)] == x for x in range(8)) and len(states) > 1
    # Test each output including the less frequent fibres.
    worst = 0.0
    for y, m in size.items():
        nc = Counter()
        for _ in range(1000):
            b = max(
                (
                    k
                    for k in range(H, 0, -1)
                    if any(trial(y, k)[1] is not None for _ in range(B))
                ),
                default=0,
            )
            for _ in range(2048):
                _, a = trial(y, b)
                if a is not None:
                    assert S[a] == y
                    nc[a] += 1
                    break
        tv = 0.5 * (
            sum(abs(nc[x] / 1000 - 1 / m) for x, z in enumerate(S) if y == z)
            + 1
            - sum(nc.values()) / 1000
        )
        worst = max(worst, tv)
    print(
        "learned, attempts, planted potential, empirical worst TV",
        loop + 1,
        *states,
        worst,
    )


def mixtures():
    # Exact hidden branch law on a pair of samplers. Replacing the
    # posterior by one representative can alter the TV estimate.
    a, b = [0, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1]
    ca, cb = Counter(a), Counter(b)
    exact = F(0)
    arbitrary = F(0)
    for z in ca.keys() | cb.keys():
        pa, pb = ca[z], cb[z]
        posterior = F(pa, pa + pb)
        exact += F(pa + pb, 16) * abs(2 * posterior - 1)
        arbitrary += F(pa + pb, 16) * abs(2 * int(pa > 0) - 1)
    assert exact == F(3, 4) and arbitrary == 1
    print("TV on sampler pair, and using any preimage", exact, arbitrary)


if __name__ == "__main__":
    check_search()
    train_tiny()
    learning()
    mixtures()
