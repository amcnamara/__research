"""Enumerate arbitrary compatible reference choices and audit the first-read coloring."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product

from bounded_witnesses_on_unknown_tables import solve


@cache
def verifier_path(mask, order, table):
    words = list(range(8))
    path = []
    for _ in range(3):
        answers = {(mask >> w) & 1 for w in words}
        if len(answers) == 1:
            break
        remaining = [i for i in order if i not in path]
        i = remaining[-1] if path and (table >> path[0]) & 1 else remaining[0]
        path.append(i)
        bit = table >> i & 1
        words = [w for w in words if (w >> i) & 1 == bit]
    assert len({(mask >> w) & 1 for w in words}) == 1
    if path:
        path.append(path[0])  # An actual repeated query on this adaptive branch.
    return bool(mask >> table & 1), tuple(path)


def all_histories(masks, orders, stats):
    tables = range(8)
    cap = max(sum((m >> z) & 1 for m in masks) for z in tables)
    width = max(len(set(verifier_path(m, order, z)[1]))
                for m, order in zip(masks, orders) for z in tables)
    profile = [max(sum(verifier_path(m, order, z)[0] and
                       len(set(verifier_path(m, order, z)[1])) >= j
                       for m, order in zip(masks, orders)) for z in tables)
               for j in range(1, width+1)]
    budget = sum(j*n for j, n in enumerate(profile, 1))
    if budget < cap*width*(width+1)//2:
        stats["finite families with a strict profile improvement"] += 1

    def check(actual, seen, rows):
        for ref in tables:
            if (ref ^ actual) & seen:
                continue
            for name, (mask, order) in enumerate(zip(masks, orders)):
                accepted, walk = verifier_path(mask, order, ref)
                if not accepted:
                    continue
                sites = sum(1 << i for i in set(walk))
                fresh = sites & ~seen
                old = sites & seen
                # Unused smallest and unused largest are both legal certificates.
                blocked = {c for c, first, _, _, _ in rows if first & old}
                colors = range(old.bit_count()+1)
                color = max(c for c in colors if c not in blocked)
                trace = (*rows, (color, fresh, ref, name, walk))
                assert fresh.bit_count()+color <= sites.bit_count()
                if fresh:
                    paid = [r for r in trace if r[0] == color and r[1]]
                    patched = actual
                    for _, first, reference, _, _ in paid:
                        patched = (patched & ~first) | (reference & first)
                    assert len({r[3] for r in paid}) == len(paid) <= cap
                    for _, _, _, w, steps in paid:
                        assert verifier_path(masks[w], orders[w], patched) == (True, steps)
                        stats["complete adaptive paths replayed on color tables"] += 1
                assert sum(r[1].bit_count() for r in trace) == (seen | fresh).bit_count()
                assert (seen | fresh).bit_count() <= cap*width*(width+1)//2
                assert (seen | fresh).bit_count() <= budget
                assert sum(bool(r[1]) for r in trace) <= cap*width
                stats["arbitrary consistent reference rounds"] += 1
                if any(r[3] == name and r[4] != walk for r in rows):
                    stats["repeated witness names on different paths"] += 1
                if (ref ^ actual) & sites:
                    assert fresh and (ref ^ actual) & sites == (ref ^ actual) & fresh
                    check(actual, seen | fresh, trace)
                else:
                    assert all(verifier_path(mask, order, z) == (True, walk)
                               for z in tables if not (z ^ actual) & sites)
                    stats["final certificates checked on all table extensions"] += 1

    for actual in tables:
        check(actual, 0, ())


def negative_controls(stats):
    for v in range(3, 10):
        seen = {}
        legal = []
        for prefix in product((False, True), repeat=v-1):
            node = 1
            answers = (*prefix, True)
            path = {}
            for bit in answers:
                path[node] = bit
                node = 2*node + int(bit)
            legal.append(all(bit == seen[i] for i, bit in path.items() if i in seen))
            seen.update({i: True for i in path})
        assert legal[0] and legal[-1] and not all(legal)
        assert len(seen) == 2**v-1 > v*(v+1)//2
        stats["inconsistent histories exceeding the one-name bound"] += 1
    # A truthful second reference can take a different accepting path for the same name.
    first, second = {0: 0, 1: 0}, {0: 1, 2: 1}
    f1, f2 = first, {i: b for i, b in second.items() if i not in first}
    assert not set(f1) & set(f2) and first[0] != second[0]
    stats["fresh-only classes falsely counting one witness twice"] += 1


def attaining_profile(widths, stats):
    def decode(g, read):
        width = widths[g]
        for j in range(width):
            if not read((g, j, 0)):
                filler = tuple(read((g, j, t)) for t in range(1, width-j))
                return g, j, filler
        return g, width, ()

    def propose(reference):
        options = [decode(g, reference.__contains__) for g in range(len(widths))]
        return next((w for w in options if w[1] < widths[w[0]]), options[0])

    def verify(w, read):
        return w == decode(w[0], read)

    def truth(address):
        return address[2] == 0

    witness, observed, paths = solve(propose, verify, truth, max(widths), len(widths))
    assert verify(witness, truth) and not paths[-1][2]
    profile = [sum(d >= j for d in widths) for j in range(1, max(widths)+1)]
    budget = sum(j*n for j, n in enumerate(profile, 1))
    assert budget == sum(d*(d+1)//2 for d in widths) == len(observed)
    stats["heterogeneous width profiles attaining the bound"] += 1
    stats["actual reads on the attaining profile policies"] += len(observed)


def main():
    stats = Counter()
    orders = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    for mask in range(256):
        all_histories((mask, 255 ^ mask, (73*mask + 51) & 255), orders, stats)
    negative_controls(stats)
    for groups in range(1, 6):
        for widths in combinations_with_replacement(range(6), groups):
            attaining_profile(widths, stats)
    for label, count in stats.items():
        print(f"{count:,} {label}")


if __name__ == "__main__":
    main()
