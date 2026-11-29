"""Keep small named products as variables and eliminate large prefix chains by cases."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_composed_gate_degree_in_native_resolution_proofs import log_lower
from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    add, compose, defining_rows, evaluate_gates, multiply, native_images,
    raw_names, row_failure, value,
)
from guarded_gate_projection_on_affine_cells import prefix_leaves


def multiplicities(n):
    m = 2
    while m*(1 << m) <= n:
        yield m, n//(m*(1 << m))
        m += 1


def block_program(n, cutoff):
    short, long = [], []
    used = 0
    for m, count in multiplicities(n):
        for _ in range(count):
            group = list(range(used, used+m))
            (short if m <= cutoff else long).append(group)
            used += m
    remaining = list(range(used, n))
    assert len(remaining)*2 >= n
    kept = []
    for group in short:
        previous = group[0]
        for father in group[1:]:
            kept.append(((previous, father), 8))
            previous = n+len(kept)-1
    if kept:
        remaining.append(n+len(kept)-1)
    long.append(remaining)
    others = []
    for group in long:
        previous = group[0]
        for father in group[1:]:
            others.append(((previous, father), 8))
            previous = n+len(kept)+len(others)-1
    return kept, long, others


def local_piece(group, stop):
    path, images = list(prefix_leaves(len(group)))[stop]
    named = [{1 << group[m.bit_length()-1]: c for m, c in f.items()} for f in images]
    return {group[j]: b for j, b in path}, named


def actual_extensions():
    stats = Counter()
    source = [(1, -2, 3), (2, 3, -1), (-3, 1, 2)]
    for p, mode in product((2, 3), ("raw", "bare", "decorated")):
        if mode == "raw":
            n = 10
            native_starts = []
        else:
            _, n, blocks = print_native(source, mode == "decorated")
            native_starts = []
            for anchor in (0, 1):
                section = native_images(source, mode == "decorated", anchor, p)
                for x in range(8):
                    full = [value(poly, x, p) for poly in section]
                    word = sum(bit << j for j, bit in enumerate(full))
                    for old_row, block in zip(source, blocks):
                        false_rows = sum(all((word >> (abs(lit)-1) & 1) == int(lit < 0)
                                             for lit in row) for row in block)
                        assert false_rows == value(row_failure(raw_names(3), old_row, p), x, p)
                        stats["original native row evaluations"] += len(block)
                    native_starts.append(full)
        kept, groups, removed = block_program(n, 2)
        keep_images, over = compose(raw_names(n), kept, p, 2)
        assert over is None
        for child, (parents, fn) in enumerate(kept, n):
            for row in defining_rows(parents, fn, child):
                assert not row_failure(keep_images, row, p)
                stats["retained defining polynomials"] += 1
        base_count = n+len(kept)
        base_names = raw_names(base_count)
        choices = [range(len(group)) for group in groups]
        for stops in product(*choices):
            names = list(base_names)
            slots = 0
            for group, stop in zip(groups, stops):
                decisions, local = local_piece(group, stop)
                names.extend(local)
                for j, _ in enumerate(local):
                    parents, fn = removed[slots+j]
                    for row in defining_rows(parents, fn, base_count+slots+j):
                        f = row_failure(names, row, p)
                        if f:
                            site = group[j]
                            indicator = base_names[site] if decisions[site] else add(
                                {0: 1}, base_names[site], p, -1)
                            assert not multiply(f, indicator, p)
                        stats["partially projected literal rows"] += 1
                slots += len(local)
            stats["full case combinations"] += 1
        starts = [evaluate_gates(bits, kept) for bits in native_starts]
        if mode == "raw":
            starts += [[x >> j & 1 for j in range(base_count)] for x in range(1 << base_count)]
        for bits in starts:
            actual = evaluate_gates(bits, removed)
            expected = list(bits)
            for group in groups:
                stop = next((i for i, j in enumerate(group[:-1]) if bits[j] == 0), len(group)-1)
                _, chosen = local_piece(group, stop)
                word = sum(b << j for j, b in enumerate(bits))
                expected.extend(value(f, word, p) for f in chosen)
            assert expected == actual
            if bits != evaluate_gates(bits[:n], kept):
                stats["inconsistent retained inputs"] += 1
            stats["complete enlarged-base words"] += 1
        # The appended retained signal must be evaluated as an independent input on the enlarged cube.
        dishonest = [1]*base_count
        dishonest[-1] = 0
        assert evaluate_gates(evaluate_gates(dishonest[:n], kept), removed)[-1] == 1
        assert evaluate_gates(dishonest, removed)[-1] == 0
        stats["off-graph final-gate controls"] += 1
    return stats


def binary_floor(positive):
    assert positive > 0
    power = positive.numerator.bit_length()-positive.denominator.bit_length()
    return power - int(positive < Fraction(2)**power)


def parameter_windows():
    stats = Counter()
    summaries = []
    for bits, p, r, cutoff in ((1024, 2, 1, 512), (1800, 3, 1, 1024), (3200, 5, 2, 2500)):
        n = 1 << bits
        l = n >> 192
        kept = 0
        used = 0
        tree_log = bits+1
        for m, count in multiplicities(n):
            used += count*m
            if m <= cutoff:
                kept += count*(m-1)
            else:
                tree_log += count*(m-1).bit_length()
        assert 2*used <= n and 2*(n-used) >= n
        assert l//(n-used) < 32
        assert tree_log <= bits+1+(n >> cutoff)
        d = l//cutoff
        estimate = log_lower(n+kept, d, p, r)
        after_tree = estimate-tree_log-(bits+2)
        assert after_tree*2 >= estimate
        for k in range(1, bits+4):
            t = n//((k+1)*(1 << (k+1)))
            strongest_projected = Fraction(n, 128*k*(16**k))
            assert strongest_projected <= Fraction(n, 256*(k+1)*(1 << (k+1)))
            assert strongest_projected <= Fraction(t, 2)+Fraction(1, 256)
            stats["all-projected degree budgets"] += 1
        summaries.append((bits, p, r, cutoff, binary_floor(after_tree)))
    return stats, summaries


if __name__ == "__main__":
    print("Retained and eliminated truth tables over the full enlarged cube", actual_extensions())
    print("Case count versus PC degree after retaining medium gates", parameter_windows())
