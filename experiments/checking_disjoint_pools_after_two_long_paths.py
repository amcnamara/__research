"""Try endpoint paths as well as actual corner meetings on the public vectors."""
from collections import defaultdict
from itertools import product
from random import Random

from aligning_two_disjoint_spare_pools_by_incidence_paths import (
    acquire_chart, bits, decode, normalize, reduce, solver, xor)


def diagonal(same=False):
    C = [[64, 128, 256], [512, 1024, 2048]]
    if same:
        return [list([9, 17, 10, 18])+A for A in C]
    return [C[i ^ j]+[x | y for x in [1 << i, 4] for y in [8 << j, 32]]
            for i, j in product(range(2), repeat=2)]


def tubes(length):
    """Two three-connected layers meet only on two labels of each shore."""
    assert length >= 3 and length % 2
    it = (1 << i for i in range(4, 6*length+12))
    M = []
    for _ in range(2):
        C = [next(it) for _ in range(3)]
        old = [1, 2, next(it)]
        for j in range(length):
            new = [next(it) for _ in range(3)] if j+1 < length else [4, 8, next(it)]
            M.append(C+[a ^ b for a, b in product(old, new)])
            old = new
    return M


def scramble(M, seed=37):
    rng = Random(seed)
    n = max(max(X) for X in M).bit_length()
    L = [1 << i for i in range(n)]
    for _ in range(20*n):
        i, j = rng.sample(range(n), 2)
        L[i] ^= L[j]
    shifts = [rng.getrandbits(n) for _ in M]

    def image(v):
        return reduce(xor, (L[i.bit_length()-1] for i in bits(v)), 0)

    return [[image(v) ^ b for v in X] for X, b in zip(M, shifts)]


def score(M, word):
    assert all(a in X for a, X in zip(word, M))
    return reduce(xor, word, 0)

def codes(chart):
    color, _, real, shifts, B, _ = chart
    image = []
    for i, X in enumerate(real):
        encounter = {a: (v, 0, 0, 0, 0) for v, a in X.items()}
        for b in B[color[i]]:
            p = [0]*5
            p[1+color[i]] = b
            p[3+color[i]] = 1
            encounter[b ^ shifts[i]] = tuple(p)
        image.append(encounter)
    return image


def exhaustive(M):
    # Compare the public target coordinate to every actual offer tuple.
    log = []
    chart = acquire_chart(M, log)
    assert chart
    image = codes(chart)
    seen = {}
    inverse = {}
    for word in product(*M):
        token = tuple(reduce(xor, j) for j in zip(*(A[x] for x, A in zip(word, image))))
        y = score(M, word)
        assert seen.setdefault(y, token) == token
        assert inverse.setdefault(token, y) == y
        goal, (S, T) = chart[-1](y)
        assert token == (goal, reduce(xor, S, 0), reduce(xor, T, 0), len(S)%2, len(T)%2)
        used = {i: A[x][0] for i, (A, x) in enumerate(zip(image, word)) if A[x][0]}
        assert score(M, decode(chart, y, used)) == y
    return log, len(seen)


def assignments(M, goal):
    """Bounded placement of idle slots for scoring only. Use the old assign()."""
    from matching_nonrooted_menus_by_their_graphic_differences import assign
    log = []
    chart = acquire_chart(M, log, short=False)
    assert chart
    color, Z, _, _, _, prepare = chart
    value = prepare(goal)
    if value is None:
        return log, []
    demand, J = value
    # Only try the all-active branch on the long cases.
    assert len(M) <= 10 or J == [[], []]
    ans = []
    for idle in range(1 << len(M) if len(M) <= 10 else 1):
        if any((k := sum(idle >> i & 1 for i, c in enumerate(color) if c == j)
                - len(labels)) < 0 or k % 2 for j, labels in enumerate(J)):
            continue
        I = [i for i in range(len(Z)) if not idle >> i & 1]
        a = assign([{x:x for x in side} for i in I for side in Z[i]], demand)
        if a is not None:
            used = dict(zip(I, (x | y for x, y in zip(a[::2], a[1::2]))))
            word = decode(chart, goal, used)
            assert score(M, word) == goal
            ans.append(word)
    return log, ans


def compare_shifts():
    M = diagonal(True)
    A, B = M[0][:4], M[1][:4]
    roots = 64 ^ 512
    by_target = defaultdict(set)
    for a, b in product(*M):
        by_target[a ^ b].add((a,b))
    classes = set()
    for p in {a ^ b ^ roots for a in A for b in B}:
        shift = p ^ roots
        classes.add(tuple(sorted((a, a ^ shift) for a in A)))
        assert {b ^ shift for b in B} == set(A)
        by_decoding = defaultdict(set)
        for a, b in product(*M):
            blue = int(b in B)
            y = a ^ b ^ (shift * blue)
            assert 1 ^ ((y >> 9).bit_count()%2) == blue
            by_decoding[y ^ (shift * blue)].add((a,b))
        assert by_decoding == by_target
    print("four alignments", len(classes), len(by_target), sum(map(len,by_target.values())))
    assert len(classes) == 4
    for same in [True, False]:
        print("scrambled", same, exhaustive(scramble(diagonal(same))))
    M = diagonal()
    print("raw", exhaustive(M))
    for y, n in [(603, 0), (219, 2), (1563, 2)]:
        count = sum(score(M, word) == y for word in product(*M))
        assert count == n
        print("diagonal", y, count)


def signed(sign):
    from checking_the_printed_losses_after_matching_graphic_choices import (
        Field, Selector, lift, printed, probe, score as loss, undo)
    from reading_two_capacity_tests_on_the_same_hidden_slots import acquire, choices, values
    from recovering_a_prescribed_red_matching_from_two_idle_pools import select
    bit = None
    for y in (219, 603):
        n, F, H, (C, mark, P) = printed(diagonal(), y, sign)
        d, G, expand, _, free = acquire(C)
        assert d == n and not free
        M, t, back = choices(d, G)
        assert back and select(M, t)[0] == "outside"
        log, ans = assignments(M, t)
        tag = (y, sign, n, len(C), log)
        if y == 219:
            assert ans
            a = back(sum(A[v] for A, v in zip(M,ans[0])))
            W = expand(a)
            u = lift(P, W)
            x = undo(n, u)
            assert not values(G,a) and not values(H,u) and not values(F,x) and not loss(C,W)
            S = Selector(W, C, sign)
            probe(Field(S.Q), S)
            bit = S.variables[2*len(W)+1]
            print(tag, "hit", a, u, x, W[mark], flush=True)
        else:
            assert not ans
            public = {abs(e): ((u>>j)&1)^int(e<0) for j,e in enumerate(P)}
            a = sum(public[e]<<j for j,e in enumerate(sorted(public)))
            bad = expand(a)
            assert lift(P,bad) == u and values(F,x) and values(H,u) and loss(C,bad)
            print(tag, "miss", loss(C,bad), flush=True)
    return bit



def paired_trial(sign):
    from checking_the_printed_losses_after_matching_graphic_choices import lift, score as loss
    from recovering_paired_slots_of_an_arbitrary_red_matching import (
        acquire, choices, paired, select, signed, values)
    E = [(0,1,1), (2,3,1), (0,2,0), (1,3,0), (0,3,0)]
    menus, demand = paired(4,E)
    # Delete the unused common spares. Leave the two private pools disjoint.
    menus = [X[3:] for X in menus]
    for k in (0, 1, 2):
        n, F, (C, mark, P) = signed(menus,demand(k),sign)
        d,G,expand,_,free = acquire(C)
        M,y,back = choices(d,G)
        assert d == n and not free and back and select(M,y)[0] == "outside"
        log, ans = assignments(M,y)
        assert log == [("graphic", 1, 0)] and bool(ans) == (k != 1)
        tag = "paired", k, sign, n, len(C), log
        if ans:
            a = back(sum(A[v] for A,v in zip(M,ans[0])))
            W = expand(a)
            u = lift(P,W)
            assert not values(G,a) and not values(F,u) and not loss(C,W)
            print(tag,"hit",u,W[mark],flush=True)
        else:
            print(tag,"empty",flush=True)

if __name__ == "__main__":
    from checking_the_printed_losses_after_matching_graphic_choices import calls, controls, packet
    compare_shifts()
    for k in (3, 5, 11, 21):
        M = scramble(tubes(k))
        y = score(M, [X[3] for X in M])
        log, ans = assignments(M,y)
        assert ans and log[0][0] == "path"
        print("paths",k,log,len(ans[0]), flush=True)
    for sign in (0, 1):
        paired_trial(sign)
    controls()
    calls(packet(), [signed(sign) for sign in (0,1)])
