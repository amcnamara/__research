"""Price spurious pairs on full literal words, including a failed initial coloring."""
from collections import Counter
from itertools import product
from random import Random

from check_terminal_pairs_on_ordered_unary_guard_forests import good
from one_internal_layer_of_guarded_matching_pairs import Layers
from terminal_pairs_on_ordered_unary_guard_forests import branches


def brute(g, t):
    return [w for w in range(1 << len(g)) if good(g, t, w)]


def check(g, t):
    stats = {}
    answer = Layers(g, t).solve(stats)
    original = brute(g, t)
    assert (answer is None) == (not original)
    if answer is not None:
        assert answer in original
    return len(original), stats


def collisions():
    for b in (0, 1):
        sizes = []
        for i, j in product(range(2), repeat=2):
            g = [(1 << (2+2*i), 0), (1 << (3+2*j), b)]+[(0, 1)]*4
            t = [(0, 0, [(0, 1)]), (0, 0, [(2, 3), (4, 5)])]
            sizes.append(check(g, t)[0])
        assert sizes == ([1, 2, 2, 1] if b else [3, 2, 2, 3])
        print("polarity and full count table", b, sizes)
    g = [(1 << (4+i), 0) for i in range(4)]+[(0, 1)]*6
    t = [(0, 0, [(0, 1)]), (0, 0, [(2, 3)]), (0, 0, [(4, 5), (6, 7), (8, 9)])]
    assert brute(g, t) == [1023]
    assert not good(g, t, 255)
    assert check(g, t)[1]["slots"] == ["low", "low", "spare"]
    t[-1][2].pop()
    assert check(g, t)[0] == 0
    # With a colliding hash the rigid proposal has one color for two forced pairs.
    # Both links have to be paid. Uniqueness then makes the binary system infeasible.
    L = Layers(g, t)
    ((slots, roles, links),) = tuple(L.plans([0]*10))
    assert slots[-1][0] == "rigid" and len(links) >= 4
    (groups,) = tuple(branches(L.f, roles, list(range(10))))
    assert L.prefixes(slots, groups, links) is None
    assert L.prefixes(slots, groups, {}) is not None
    print("unsafe prune", 255, "correct", 1023, "removing spare impossible")


def separated():
    # Three high products are mandatory. Two coincide in the first hash.
    n = 2048
    g = [(1 << (n-6+j), 0) for j in range(6)]+[(0, 1)]*(n-6)
    t = [(0, 0, [(j, j+3)]) for j in range(3)]
    t.append((0, 0, [(n-6+j, n-3+j) for j in range(3)]))
    s = {}
    w = Layers(g, t).solve(s)
    assert good(g, t, w) and w == (63 << (n-6))+63
    assert s['colors'] > 1 and s['slots'] == ['low']*3+['rigid']*3
    print("first successful color and six slots", s)


def ordered():
    # All ordered literal guards on five flags, all disjoint pairings
    # up to permutation within each pair and of rows, singleton or joint tests.
    seen = yes = 0
    for n in (5,):
        menus = [[(0, 1), (0, 0)]+[(1 << j, b) for j in range(i+1, n) for b in range(2)]
                 for i in range(n)]
        for g in product(*menus):
            for hidden in range(n):
                ports = [p for p in range(n) if p != hidden]
                # Test the literal restriction including negative edges.
                depth = [0]*n
                for i in reversed(range(n)):
                    j = g[i][0].bit_length()-1
                    depth[i] = (i != hidden)+(depth[j] if j >= 0 else 0)
                if max(depth) > 2:
                    continue
                for r in ports[1:]:
                    left = ports[0], r
                    right = tuple(p for p in ports if p not in left)
                    for t in ([(0, 0, [left, right])],
                              [(0, 0, [left]), (0, 0, [right])]):
                        seen += 1
                        yes += bool(check(g, t)[0])
    print("all five-flag tests, feasible", seen, yes)
    try:
        Layers([(2, 0), (4, 0), (0, 1), (0, 1)], [(0, 0, [(0, 1), (2, 3)])])
    except ValueError:
        pass
    else:
        raise AssertionError("tested grandchild accepted")


def bigger():
    rng = Random(508941)
    by = Counter()
    stages = Counter()
    for m in (7, 9, 10, 12):
        for _ in range(330):
            n = 2*rng.randint(3, m//2)
            ids = list(range(m))
            rng.shuffle(ids)
            ports = ids[:n]
            g = []
            # First assign guards in generation order, then print reversed.
            depth = []
            for i in reversed(range(m)):
                at = int(i in ports)
                options = [(0, 1)] + [(1 << j, b) for j in range(i+1, m)
                                      if depth[m-1-j]+at <= 2 for b in range(2)]
                rule = rng.choice(options)
                g.append(rule)
                depth.append(at+(depth[m-rule[0].bit_length()] if rule[0] else 0))
            g.reverse()
            t = [(0, 0, []) for _ in range(rng.randint(1, min(4, n//2)))]
            for j in range(n//2):
                t[j if j < len(t) else rng.randrange(len(t))][2].append(tuple(ports[2*j:2*j+2]))
            cnt, st = check(g, t)
            by[bool(cnt)] += 1
            stages.update(st.get('slots', []))
    print("mixed literal words, actions", by, stages)
    assert len(stages) == 3 and len(by) == 2


if __name__ == "__main__":
    collisions()
    separated()
    ordered()
    bigger()
