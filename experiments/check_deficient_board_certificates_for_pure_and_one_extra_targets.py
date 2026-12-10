"""All raw boards through side four, exact small packings and ordinary source decisions."""

from collections import Counter
from itertools import permutations

from deficient_reference_boards_for_singleton_sat_proofs import exclusion, four_bridges, spoke_mask, spokes
from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges
from locally_writing_matching_masks_from_sat_assignment_tests import board


def promised(side):
    permutations_ = tuple(permutation_edges(p) for p in permutations(range(side)))
    exact = {p | (1 << k) for p in permutations_ for k in range(side * side) if not p >> k & 1}
    return permutations_, exact, set(permutations_) | exact


def certificate_test():
    for n in (2, 3, 4):
        ps, _, allowed = promised(n)
        hist, negative = Counter(), Counter()
        comparisons = 0
        pattern_cache = {}
        for z in range(1 << (n * n)):
            cert = exclusion(n, z)
            assert (cert is None) == (z in allowed)
            if cert is None:
                continue
            assert cert and cert.bit_count() <= max(4, n)
            key = cert, cert & z
            if key not in pattern_cache:
                assert all((z ^ target) & cert for target in allowed)
                pattern_cache[key] = True
                comparisons += len(allowed)
            hist[cert.bit_count()] += 1
            if not any(z & p == p for p in ps):
                negative[cert.bit_count()] += 1
        print("Side, returned certificate sizes, deficient inputs, distinct signed patterns/comparisons:",
              n, sorted(hist.items()), sorted(negative.items()), len(pattern_cache), comparisons)


def saturated_degree_three():
    n = 3
    ps, _, allowed = promised(n)
    counts = Counter()
    total_obstructions = set()
    for z in range(1 << 9):
        if any(z & p == p for p in ps):
            continue
        changes = [p ^ z for p in allowed]

        def disjoint(start, used, amount):
            if amount == 4:
                # Every changed coordinate of a cost-one entry is one literal.
                all_marks = z ^ used
                assert not any(all_marks & p == p for p in ps)
                total_obstructions.add((z, all_marks))
            counts[amount] += 1
            for i in range(start, len(changes)):
                if not changes[i] & used:
                    disjoint(i + 1, used | changes[i], amount + 1)

        disjoint(0, 0, 0)
    assert max(counts) == 4 and len(total_obstructions) == 9
    print("Disjoint labelled repairs on deficient side-three boards, distinct saturated images:",
          sorted(counts.items()), sorted(total_obstructions))


def writers():
    controls = total_weights = queries = 0
    for n in range(2, 9):
        ps = tuple(permutation_edges(p) for p in permutations(range(n))) if n <= 5 else None
        for layout in ("spokes", "exact-extra", "four-bridges"):
            if layout == "four-bridges" and n != 3:
                continue
            groups = 4 if layout == "four-bridges" else n
            for t in (1, 2, 4):
                locations = groups * t
                for w in (None, *range(locations)):
                    def cell(i, j):
                        nonlocal queries
                        trace = []

                        def read(address):
                            trace.append(address)
                            return address == w

                        if layout == "four-bridges":
                            result = four_bridges(locations, i, j, read)
                        else:
                            result = spokes(n, locations, i, j, read, exact_extra=layout == "exact-extra")
                        assert len(trace) <= t and len(set(trace)) == len(trace)
                        queries += len(trace)
                        return result

                    z = board(n, cell)
                    assert (exclusion(n, z) is None) == (w is not None)
                    if w is not None and layout != "spokes":
                        assert z.bit_count() == n + 1
                    if ps is not None:
                        assert sum(z & p == p for p in ps) == int(w is not None)
                    controls += 1
            if n > 5:
                continue
            for word_mask in range(1 << groups):
                def mark(w):
                    return bool(word_mask >> w & 1)
                if layout == "four-bridges":
                    z = board(n, lambda i, j: four_bridges(groups, i, j, mark))
                else:
                    z = board(n, lambda i, j: spokes(n, groups, i, j, mark,
                                                     exact_extra=layout == "exact-extra"))
                exists = any(z & p == p for p in ps)
                if layout != "four-bridges":
                    assert exists == bool(word_mask)
                if layout == "spokes":
                    keep = spoke_mask(n, lambda i, j: bool(z >> (n * i + j) & 1))
                    assert (keep & z in ps) == bool(word_mask)
                total_weights += 1
    print("Bounded assignment-local writers, traced individual SAT reads, unrestricted weight boards:",
          controls, queries, total_weights)


def dense_rectangle():
    for n in range(3, 8):
        a = (n + 1) // 2
        b = n + 1 - a
        holes = [n * i + j for i in range(a) for j in range(b)]
        full = (1 << (n * n)) - 1
        base = full ^ sum(1 << h for h in holes)
        ps = tuple(permutation_edges(p) for p in permutations(range(n)))
        assert not any(base & p == p for p in ps)
        for h in holes:
            z = base | (1 << h)
            assert any(z & p == p for p in ps) and exclusion(n, z) is not None
        print("Dense Hall rectangle side, singleton addresses, repair size:", n, len(holes), z.bit_count())


if __name__ == "__main__":
    certificate_test()
    saturated_degree_three()
    writers()
    dense_rectangle()
