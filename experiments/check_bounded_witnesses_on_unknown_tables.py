"""Check adaptive accepting paths, their joint witnesses, and the exact greedy read price."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from bounded_witnesses_on_unknown_tables import CompatibleWitnesses, color_acceptances, solve


def validate(rounds, width, cap, verify, stats):
    colors = color_acceptances(rounds)
    classes = defaultdict(list)
    for (w, path, fresh, _), color in zip(rounds, colors):
        assert len(dict(path)) <= width
        assert len(fresh) <= width + 1 - color
        assert color <= width + 1 and (color <= width or not fresh)
        classes[color].append((w, path))
    for items in classes.values():
        accepted = set()
        combined = {}
        for w, path in items:
            assert w not in accepted
            accepted.add(w)
            for i, bit in path:
                assert combined.setdefault(i, bit) == bit
        assert len(accepted) <= cap
        assert all(verify(w, lambda i: combined.get(i, False)) for w in accepted)
        stats["compatible color classes with distinct verified names"] += 1
    assert sum(len(r[2]) for r in rounds) <= cap*width*(width+1)//2


def tiny_relations(stats):
    # Each of four words can admit any nonempty subset of three named witnesses.
    for masks in product(range(1, 8), repeat=4):
        cap = max(m.bit_count() for m in masks)
        def verify(w, read):
            if w not in (0, 1, 2):
                return False
            first = w % 2
            a = int(read(first))
            options = [masks[z] >> w & 1 for z in range(4) if z >> first & 1 == a]
            if options[0] == options[1]:
                return bool(options[0])
            z = (a << first) | (int(read(1-first)) << (1-first))
            assert int(read(first)) == a
            return masks[z] >> w & 1

        for true, reverse in product(range(4), (False, True)):
            def propose(ref):
                return next(w for w in ((2, 1, 0) if reverse else (0, 1, 2))
                            if verify(w, ref.__contains__))
            found, trace, history = solve(propose, verify, lambda i: true >> i & 1, 2, cap)
            assert found is not None and masks[true] >> found & 1
            assert len(trace) == len(dict(trace))
            for z in range(4):
                if all((z >> i & 1) == b for i, b in trace):
                    assert masks[z] >> found & 1
                    stats["completions verifying the returned true witness"] += 1
            validate(history, 2, cap, verify, stats)
            names = [h[0] for h in history]
            stats["repeated names on distinct accepting branches"] += len(names) - len(set(names))
            stats["exhaustive two-bit relations and reference choices"] += 1


def sharp_policy(width, groups, stats):
    # A witness names a group and its first zero, including its private filler word.
    def decode(g, lookup):
        for j in range(width):
            if not lookup((g,j,0)):
                y = sum(int(lookup((g,j,t))) << (t-1) for t in range(1,width-j))
                return g, j, y
        return g, width, 0

    def verify(w, lookup):
        return isinstance(w, tuple) and w == decode(w[0], lookup)

    def propose(ref):
        options = [decode(g, ref.__contains__) for g in range(groups)]
        return next((w for w in options if w[1] < width), options[0])

    true = lambda i: i[2] == 0
    found, trace, history = solve(propose, verify, true, width, groups)
    assert verify(found, true) and len(trace) == groups*width*(width+1)//2
    assert len(history) == groups * width + 1 and not history[-1][2]
    assert list(color_acceptances(history)[:-1]) == list(range(1, width+1)) * groups
    validate(history, width, groups, verify, stats)
    stats["policies attaining the triangular true-read bound"] += 1
    stats["actual reads on the sharp legal reference policies"] += len(trace)


def adaptive_verifiers(stats):
    rng = Random(918543)
    for size in (4, 5, 6):
        for trial in range(32):
            # Each group partitions the cube by a different binary decision tree.
            # Several leaves may carry the same witness name inside that group.
            groups = 1 + trial % 4
            trees = [[rng.randrange(size) for _ in range(7)] for _ in range(groups)]
            leaves = [[rng.randrange(3) for _ in range(8)] for _ in range(groups)]
            def output(ref, g):
                node = 0
                for _ in range(3):
                    node = 2*node + 1 + int(ref(trees[g][node]))
                return g, leaves[g][node-7]
            def verify(w, ref):
                return w is not None and 0 <= w[0] < groups and w == output(ref, w[0])
            for true in range(1 << size):
                tries = 0
                def propose(ref):
                    nonlocal tries
                    tries += 1
                    if tries % 3 == 1:
                        return None
                    return output(ref.__contains__, rng.randrange(groups))
                lookup = lambda i: true >> i & 1
                found, trace, history = solve(propose, verify, lookup, 3, groups, attempts=2)
                assert found is not None and verify(found, lookup)
                validate(history, 3, groups, verify, stats)
                assert len(trace) == len(dict(trace))
                stats["validated adaptive witness trials with rejected proposals"] += 1
            empty, trace, history = solve(lambda _: None, verify, lambda _: True, 3, groups, attempts=3)
            assert (empty,trace,history) == (None,(),())


def check_alternative(stats):
    for sites in range(2, 9):
        for cap in range(1, min(4,sites)+1):
            # The default is always valid. Each zero site supplies one extra name.
            def verify(name, lookup):
                return name == sites or not lookup(name)
            def propose(ref):
                return next((i for i in range(sites) if i not in ref), sites)
            for true in range(1 << sites):
                lookup = lambda i: bool(true >> i & 1)
                result, observations, _ = solve(propose, verify, lookup, 1, cap, certify_excess=True)
                assert len(observations) <= cap
                if isinstance(result, CompatibleWitnesses):
                    forced = dict(result.overwrites)
                    assert len(set(result.names)) == cap+1
                    assert len(forced) <= cap+1
                    for w in range(1 << sites):
                        if all((w >> j & 1) == bit for j, bit in forced.items()):
                            assert all(verify(name, lambda j: w >> j & 1) for name in result.names)
                            stats["completions of an excess-witness certificate"] += 1
                    if true == (1 << sites)-1:
                        assert sum(verify(w, lookup) for w in range(sites+1)) == 1
                        stats["actual unique tables with a verified nearby excess"] += 1
                else:
                    assert verify(result,lookup)
                    stats["true witnesses under the capped disjunction"] += 1


def main():
    stats = Counter()
    tiny_relations(stats)
    adaptive_verifiers(stats)
    check_alternative(stats)
    for width, groups in product(range(1, 10), range(1, 8)):
        sharp_policy(width, groups, stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
