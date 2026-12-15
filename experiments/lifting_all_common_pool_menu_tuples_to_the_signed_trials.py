"""Count both menu fibers, then propagate every lifted word on the signed clauses."""
from collections import Counter, defaultdict, deque
from functools import reduce
from itertools import product
from operator import xor

import reading_two_capacity_tests_on_the_same_hidden_slots as public
from two_families_of_odd_demands_on_the_same_slots import fixture
from weights_on_both_sides_of_a_public_whitney_flip import score, truth


def solutions(menus, target, lift):
    # Independent meet-in-the-middle on actual public menu contributions.
    h = len(menus)//2
    left = defaultdict(list)
    for a in product(*[m.items() for m in menus[:h]]):
        left[reduce(xor, (k for k, _ in a), 0)].append(sum(v for _, v in a))
    for b in product(*[m.items() for m in menus[h:]]):
        y = reduce(xor, (k for k, _ in b), target)
        for val in left.get(y, ()):
            yield lift(val+sum(v for _, v in b))


def propagate(rows, keys, words):
    # Verify all positive projections simultaneously. Initial units are
    # the literal words and the unique assignment of the seven-clause anchor.
    hist = Counter(tuple(sorted(map(abs, row))) for row in rows)
    abc, = [x for x, n in hist.items() if n == 7]
    tests = [c for c in rows if tuple(sorted(map(abs, c))) == abc]
    candidates = [a for a in product(*[(v, -v) for v in abc])
                  if all(set(c).intersection(a) for c in tests)]
    anchor, = candidates
    full = (1 << len(words))-1
    force = defaultdict(int)
    todo = deque()

    def put(l, bits):
        increase = bits & ~force[l]
        if increase:
            assert not force[-l] & increase
            force[l] |= increase
            todo.append((l, increase))

    for a in anchor:
        put(a, full)
    assert len(keys) == len(set(keys))
    for i, v in enumerate(keys):
        bit = sum((w >> i & 1) << j for j, w in enumerate(words))
        put(v, bit)
        put(-v, bit ^ full)

    watches = defaultdict(list)
    for a, b, c in rows:
        watches[-a].append((-b, c, -c, b))
        watches[-b].append((-a, c, -c, a))
        watches[-c].append((-a, b, -b, a))
    while todo:
        l, bits = todo.popleft()
        for b, c, d, e in watches[l]:
            if force[b] & bits:
                put(c, force[b] & bits)
            if force[d] & bits:
                put(e, force[d] & bits)
    names = {abs(l) for c in rows for l in c}
    assert all((force[v] ^ force[-v]) == full for v in names)
    assert all((force[a] | force[b] | force[c]) == full for a, b, c in rows)
    return {v: force[v] for v in names}


def signed(pin, sign, extra=False, neutral=False):
    s = 3+neutral
    n, F, H, C, mark, P, mix = fixture(pin=pin, sign=sign, s=s, extra=extra, neutral=neutral)
    d, G, expand, _, free = public.acquire(C)
    assert d == n and free == 0 and P[0] == mark*(1 if sign else -1)
    m, y, lift = public.choices(n, G)
    picked, stats = score(m, y, 3, s, extra, neutral, pin)
    words = list(solutions(m, y, lift))
    assert len(words) == len(set(words)) == sum(stats[3].values())
    if not pin:
        assert not words and picked is None
    else:
        keys = sorted(map(abs, P))
        packed = propagate(C, keys, words)
        witness = lift(sum(U[w] for U, w in zip(m, picked)))
        assert witness in words
        for w in [words[0], witness, words[-1]]:
            physical = expand(w)
            k = words.index(w)
            assert physical == {v: u >> k & 1 for v, u in packed.items()}
            assert truth(G, w)
            primary = sum((physical[abs(l)] ^ (l < 0)) << i for i, l in enumerate(P))
            old = sum(((a ^ ((a >> 1) & primary).bit_count()) & 1) << i
                      for i, a in enumerate(mix))
            assert old >> (n-1) == 1 and truth(F, old) and truth(H, primary)
    print("sign", sign, "pin", pin, "extra", extra, "neutral", neutral,
          len(C), len(words), stats, flush=True)


if __name__ == '__main__':
    for extra, neutral in ((False, False), (True, False), (False, True)):
        for pin, sign in product((1, 0), (0, 1)):
            signed(pin, sign, extra, neutral)
