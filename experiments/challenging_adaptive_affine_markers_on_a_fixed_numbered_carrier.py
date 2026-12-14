"""Recover affine shifts by summing physical packet links and trace all replies."""
from collections import Counter
from itertools import product
from one_common_pair_of_checks_for_all_affine_marker_queries import AffinePrint, outer
from mixing_the_lower_and_upper_checks_at_different_public_pivots import pivots

# x+y=z mod 2 and a final pinned true variable.
F = ((1, 2, -3), (1, -2, 3), (-1, 2, 3), (-1, -2, -3), (4,))
TRUTH = {(x, y, x ^ y, 1) for x, y in product(range(2), repeat=2)}


def trial(p, b):
    # Sum a chain in the signed wire coordinates, without assuming that
    # the printed coefficients came from a particular nullspace basis.
    answer = {3: [], 5: []}
    calls = []
    N = len(p.pools)
    for q, row, after in p.packets:
        calls.extend(row)
        if after:
            continue
        occurrences = Counter(calls)
        for literal in occurrences:
            if abs(literal) > p.last:
                assert occurrences[literal] == occurrences[-literal] == 1
            else:
                assert abs(literal) in (1, p.last) or 6 <= abs(literal) < p.last
        intercept = occurrences[-p.last]+b*occurrences[1]+(1-b)*occurrences[-1]
        eq = []
        for group in p.pools:
            coeff, = {occurrences[p.mask[i]]-occurrences[-p.mask[i]] for i in group}
            intercept += sum(occurrences[-p.mask[i]] for i in group)+59*coeff
            eq.append(coeff % q)
        answer[q].append(eq+[intercept % q])
        calls = []
    assert not calls
    return answer


def solve(q, A):
    cols, rows = pivots(q, A)
    n = len(A[0])-1
    assert len(cols) == len(A) == n-4 and cols[-1] < n
    free = sorted(set(range(n))-set(cols))
    for w in product(range(q), repeat=4):
        y = [0]*n
        for i, b in zip(free, w):
            y[i] = b
        for j, row in zip(cols, rows):
            y[j] = -(row[-1]+sum(row[i]*y[i] for i in free)) % q
        yield tuple(y)


def join(A):
    def blocked(y):
        return sum(1 << i for i, a in enumerate(y) if a == 0)
    left = [(blocked(y), y) for y in solve(3, A[3])]
    right = [(blocked(y), y) for y in solve(5, A[5])]
    assert (len(left), len(right)) == (81, 625)
    found = {}
    for i, t in left:
        for j, u in right:
            if i & j:
                continue
            W = tuple((10*a+6*b) % 15 for a, b in zip(t, u))
            assert min(W) > 0
            assignment = tuple((W[13*i]+2) % 15 for i in range(4))
            assert assignment not in found
            found[assignment] = W
    return found


def carrier():
    s = outer(4, F)
    p = AffinePrint(s, None)
    print('carrier', len(p.pools), len(p.packets), len(p.header))
    zero = trial(p, 0)
    assert zero == trial(p, 1)
    assert set(join(zero)) == TRUTH
    possible = {()}
    outcomes = Counter()
    bykey = {}
    for i in range(4):
        next_set = set()
        for prefix in product(range(2), repeat=i):
            z = AffinePrint(s, i, fixed=prefix)
            assert (p.header, p.mask, p.pools, p.swaps, p.last, p.start) == (
                z.header, z.mask, z.pools, z.swaps, z.last, z.start)
            arms = []
            for b in (0, 1):
                A = trial(z, b)
                for q in (3, 5):
                    assert [v[:-1] for v in A[q]] == [v[:-1] for v in zero[q]]
                    delta = [(v[-1]-w[-1]) % q for v, w in zip(zero[q], A[q])]
                    expected = [(5+t) % q for t in prefix+(b,)]
                    assert delta == expected+[0]*(len(delta)-len(expected))
                ans = join(A)
                assert set(ans) == {x for x in TRUTH if x[:i+1] == prefix+(b,)}
                arms.append(ans)
                if prefix in possible and ans:
                    next_set.add(prefix+(b,))
            bykey[prefix] = arms
            outcomes[sum(map(bool, arms))] += 1
        possible = next_set
    assert outcomes == {0: 4, 1: 8, 2: 3}
    print('replies', outcomes, possible, flush=True)
    assert possible == TRUTH
    return s, bykey


def transcripts(M):
    # A four-tape kernel. At a flexible call emit the public coordinate
    # of our two-coin tape. At a forced parity call invert on a match.
    def ask(prefix, tape):
        u, v = M[prefix]
        if u and v:
            return tape[len(prefix)]
        if len(prefix) == 2:
            assert bool(u) != bool(v)
            return int(bool(v)) ^ int(prefix == tape)
        return int(bool(v))

    def walk(tapes):
        prefix = ()
        while len(prefix) < 4:
            prefix += (ask(prefix, tapes[len(prefix)]),)
        return prefix in TRUTH
    tapes = list(product(range(2), repeat=2))
    assert all(sum(ask(p, t) == (p[0] ^ p[1]) for t in tapes) == 3 for p in tapes)
    fixed = sum(walk([t]*4) for t in tapes)
    fresh = sum(walk(seq) for seq in product(tapes, repeat=4))
    assert (fixed, fresh) == (0, 192)
    # Challenge all arbitrary replies on both/empty states. For all
    # 2^7 policies, one mistaken parity reply cannot be rescued.
    slack = [p for p, (u, v) in M.items() if bool(u) == bool(v)]
    assert len(slack) == 7
    legal = Counter()
    for seq in product(range(2), repeat=len(slack)):
        policy = dict(zip(slack, seq))
        for error in (0, 1):
            prefix = ()
            while len(prefix) < 4:
                u, v = M[prefix]
                b = policy.get(prefix, int(bool(v))) ^ (error and len(prefix) == 2)
                prefix += (b,)
            if not error:
                legal[prefix] += 1
            assert (prefix in TRUTH) == (not error)
    assert legal == {x: 32 for x in TRUTH}
    print("off-promise policies", legal, "one shared", fixed, "fresh", fresh)


if __name__ == '__main__':
    _, M = carrier()
    transcripts(M)
