"""Compare both first choices to simultaneous rerouting in the raw input grammar."""
from random import Random
from collections import Counter

from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead
from check_public_addresses_from_disconnected_demands_with_paired_exclusions import source, score
from public_addresses_from_disconnected_demands_with_paired_exclusions import PairedPublic, public as old
from public_pairs_with_color_dependent_exclusions import DifferentPartners, reroute, Selector, public


def trap(b, m, seed, big):
    raw, names, p = source(b, m, (1 << (m-2)), seed)
    u = PairedPublic(raw)
    a = u.projection(0)
    dest = u.place(a, ignore_pairs=True)
    lane = {(t, i): lit for t, i, lit in u.leaf.values()}
    added = set()
    gap = (u.k-25)//2 if big else 3
    for side in (1, 0):
        other = [i for i in u.sites if int(a[i] == u.pos[i]) != side]
        block = other[:len(other)-u.k+gap]
        for t, i in dest.items():
            if u.side[t] != side:
                continue
            partner, original = u.ban[t, i]
            for j in block:
                if j in u.dom[partner] and j != original:
                    added.add(tuple(sorted((lane[t, i], lane[partner, j], names[3]))))
    rows = list(raw)+sorted(added)
    rng = Random(seed+1)
    rng.shuffle(rows)
    return tuple(rows), names, p, u, gap


def diagnose(v, imprint, gap):
    a = v.projection(0)
    dest = v.place(a, ignore_pairs=True)
    assert dest == imprint.place(imprint.projection(0), ignore_pairs=True)
    assert a == imprint.projection(0)
    survivors = []
    for side in (1, 0):
        # Grant the opposite side every destination allowed to at least
        # one row. Every edited first token can release at most one hit
        # in the final opposite matching outside that entire union.
        live = set()
        for t, u in v.mate.items():
            fixed = dest[t if side else u]
            for j in v.dom[t]:
                if int(a[j] == v.pos[j]) != side:
                    pair = (fixed, j) if side else (j, fixed)
                    if pair not in v.forbidden[t]:
                        live.add(j)
        assert len(live)+gap <= v.k
        survivors.append(len(live))
    return survivors


def check(b, m=3, seed=92783, big=True, lines=False):
    rows, names, src, prev, gap = trap(b, m, seed, big)
    v = DifferentPartners(rows)
    assert v.count == prev.count and v.marker == prev.marker
    assert sum(v.degrees)+8 <= v.k
    if big:
        assert 2*max(v.degrees) > v.k
    survivors = diagnose(v, prev, gap)
    print('Source', b, m, big, len(rows), v.degrees, gap, survivors,
          'marker', names[1], 'count', v.count, flush=True)
    if b == 0 and big:
        assert old(rows) is None
        pinned = rows + ((names[2], names[3], names[4]),)
        assert public(pinned) is None and DifferentPartners(pinned).count == 0
    for index in (0, v.count//2, v.count-1):
        word = v.unrank(index)
        x = score(word, rows, names, src)
        assert sum(x) == src.size+13*b
        assert all(len({t, i, j, l}) == 4 and incoming >= v.k-min(v.degrees)-4
                   for t, i, j, l, incoming in v.trace)
        print('Actual rank', index, 'repairs', len(v.trace), flush=True)
        if index == 0:
            assert len(v.trace)*4 >= gap
        if lines and index == 0:
            for sign in (0, 1):
                model = Selector(word, rows, sign)
                print('First lead', b, sign, model.labels, lead(model), flush=True)
            Selector.evaluate.cache_clear()


def artificial():
    """Independent local stress test. Every initial placement is bad."""
    rng = Random(830549)
    tests, largest = 0, 0
    for k in (10, 11, 17, 31, 45):
        positions = {i: (i, k+i) for i in range(k)}
        both = {i: set(range(2*k))-{(i+1) % k, k+(i+2) % k} for i in range(k)}
        for _ in range(20):
            degree = (k-8)//2
            f = {}
            for i in range(k):
                f[i] = {positions[i]}
                left = Counter([i])
                right = Counter([k+i])
                for _ in range(k*k):
                    x, y = rng.randrange(k), k+rng.randrange(k)
                    if (x, y) in f[i] or x not in both[i] or y not in both[i]:
                        continue
                    if left[x] < degree and right[y] < degree:
                        f[i].add((x, y))
                        left[x] += 1
                        right[y] += 1
            log = []
            result = reroute(positions, both, f, log)
            assert sorted(x for x, _ in result.values()) == list(range(k))
            assert sorted(y for _, y in result.values()) == list(range(k, 2*k))
            assert all({x, y} <= both[i] and (x, y) not in f[i]
                       for i, (x, y) in result.items())
            assert len(log)*4 >= k
            tests += 1
            largest = max(largest, len(log))
    print('All bad starts', tests, largest, flush=True)


if __name__ == '__main__':
    artificial()
    check(0, lines=True)
    check(1, lines=True)
    check(0, big=False)
