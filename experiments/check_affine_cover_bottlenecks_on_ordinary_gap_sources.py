"""Exact affine-cover, projected-native rank, restriction and clause-search bottleneck checks."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random

from affine_spans_of_sparse_single_corner_packets import sites
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from entropy_of_quadratic_encoders_on_energy_shells import binary_rank
from named_bit_refutations_with_shared_residual_cubes import overlap_price
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def affine_covers():
    q = 3
    universe = (1 << (1 << q))-1
    spaces = {frozenset({0})}
    for x in range(1 << q):
        spaces |= {frozenset(set(space) | {u ^ x for u in space}) for space in spaces}
    cosets = {}
    for space in spaces:
        direction = sum(1 << x for x in space)
        for y in range(1 << q):
            cosets[sum(1 << (x ^ y) for x in space)] = direction
    stats = Counter()
    for size in range(1, 5):
        for choice in combinations(cosets, size):
            cover = 0
            for part in choice:
                cover |= part
            stats["affine families examined"] += 1
            if cover != universe:
                continue
            irredundant = True
            for j, part in enumerate(choice):
                private = part
                for i, other in enumerate(choice):
                    if i != j:
                        private &= ~other
                irredundant &= bool(private)
            if irredundant:
                intersection = universe
                for part in choice:
                    intersection &= cosets[part]
                dim = intersection.bit_count().bit_length()-1
                assert q-dim+1 <= len(choice)
                stats["irredundant binary covers"] += 1
                stats["equality cases"] += q-dim+1 == len(choice)
    return stats


def native_rank(rows):
    middle = 0
    ends = []
    for a, b, c in rows:
        middle |= 1 << b
        ends.append((1 << a) | (1 << c))
    basis = {}
    active = 0
    for i, edge in enumerate(ends):
        v, used = edge & ~middle, 1 << i
        while v:
            j = v.bit_length()-1
            if j not in basis:
                basis[j] = v, used
                break
            old, witness = basis[j]
            v, used = v ^ old, used ^ witness
        else:
            active |= used
    delta = len(ends)-len(basis)
    active_out = [ends[i] & ~middle for i in sites(active)]
    outside = Counter(j for edge in active_out for j in sites(edge))
    assert all(v >= 2 for v in outside.values())
    h, o = len(active_out), len(outside)
    out_rank = binary_rank(active_out)
    assert h-out_rank == delta and 3*out_rank >= 2*o
    ell = middle.bit_count()
    assert 8*(ell+o) >= 15*h and 15*delta <= 8*ell
    rank = binary_rank([*(1 << j for j in sites(middle)), *ends])
    assert rank == len(rows)+ell-delta and 15*(rank-len(rows)) >= 7*ell
    return delta, h


def physical_ranks():
    rng = Random(40)
    stats = Counter()
    templates = [[(i, m+i, (i+1) % m) for i in range(m)] for m in (3, 5, 8)]
    templates += [[(i+1, 0, i+13) for i in range(9)],
                  [(0, 1, 2), (3, 0, 4), (5, 2, 6), (7, 3, 8), (9, 6, 10)]]
    for base in templates:
        for how in range(12):
            ordered = [tuple(rng.sample(row, 3)) if how else row for row in base]
            for active in range(1, 1 << len(base)):
                rows = [ordered[i] for i in sites(active)]
                assert 8*len({j for row in rows for j in row}) >= 15*len(rows)
                delta, h = native_rank(rows)
                stats["native form ranks"] += 1
                stats["nontrivial outside dependencies"] += delta > 0
                stats["active edges in kernel unions"] += h
    for signs in product((-1, 1), repeat=3):
        row = tuple(s*(i+1) for i, s in enumerate(signs))
        for decorated, anchor in product((False, True), range(2)):
            _, _, blocks = print_native([row], decorated)
            native = literal_masks(blocks[0])
            bad = []
            for x in range(8):
                truth = [((x >> i) & 1) ^ (s < 0) for i, s in enumerate(signs)]
                raw_fail = truth[1] == 0 and truth[0] == truth[2]
                full = lift_word([row], x, decorated, anchor, True)
                assert loss(native, full) == raw_fail
                if raw_fail:
                    bad.append(x)
                stats["literal native row checks"] += len(native)
            assert len(bad) == 2 and bad[0] ^ bad[1] == 5
    return stats


def exact_cover_search():
    q = 7
    rng = Random(514)
    triples = list(combinations(range(1, q+1), 3))
    words = range(1 << q)
    universe = (1 << (1 << q))-1
    for _ in range(500):
        rows = [tuple(v*(-1 if rng.getrandbits(1) else 1) for v in scope) for scope in triples]
        masks = literal_masks(rows)
        if all(loss(masks, x) for x in words):
            break
    else:
        raise AssertionError("fixed search did not produce its ordinary negative")
    stats = Counter()
    for physical in (False, True):
        bad_sets = []
        for row in rows:
            bad = 0
            for x in words:
                truths = [((x >> (abs(v)-1)) & 1) ^ (v < 0) for v in row]
                failed = (truths[1] == 0 and truths[0] == truths[2]) if physical else not any(truths)
                if failed:
                    bad |= 1 << x
            bad_sets.append(bad)
        containing = [[i for i, event in enumerate(bad_sets) if event >> x & 1] for x in words]
        @cache
        def cover(state):
            if not state:
                return ()
            x = min(sites(state), key=lambda j: len(containing[j]))
            options = [(i, *cover(state & ~bad_sets[i])) for i in containing[x]]
            return min(options, key=len)
        root = cover(universe)
        assert len(root) > 2
        basis = [1 << j for j in range(q)]
        for _ in range(24):
            i, j = rng.sample(range(q), 2)
            basis[i] ^= basis[j]
        queries = [sum(1 << x for x in words if (x & b).bit_count() % 2) for b in basis]
        def visit(state, depth):
            chosen = cover(state)
            z = len(chosen)
            assert z >= 1
            masks = []
            for i in chosen:
                a, b, c = [1 << (abs(v)-1) for v in rows[i]]
                masks.extend((b, a ^ c) if physical else (a, b, c))
            assert binary_rank(masks) <= depth+z-1
            stats["minimum cover bottleneck ranks"] += 1
            if z == 1:
                return
            cut = queries[depth]
            left, right = state & ~cut, state & cut
            assert z <= len(cover(left))+len(cover(right))
            visit(left, depth+1)
            visit(right, depth+1)
        visit(universe, 0)
        stats["ordinary root measure" if not physical else "projected native root measure"] = len(root)
        stats["exact restricted set-cover subproblems"] += cover.cache_info().currsize
    return stats


def sharp_covers_and_prices():
    stats = Counter()
    for z in (2, 3, 8, 17, 64):
        forms = [(1 << (3*j), 1 << (3*j+1), 1 << (3*j+2)) for j in range(z)]
        for physical in (False, True):
            constrained = [(a ^ b ^ c) for a, b, c in forms] if physical else [
                v for a, b, c in forms for v in (a ^ b, b ^ c)]
            constrained.append(sum(b for _, b, _ in forms))
            observed = [v for a, b, c in forms for v in ((b, a ^ c) if physical else (a, b, c))]
            codim, rank = binary_rank(constrained), binary_rank(observed)
            assert rank-codim == z-1
            for j in range(z):
                shifts = [1 if i != j else 0 for i in range(z)]
                word = sum((b | c if physical else a | b | c)*t
                           for (a, b, c), t in zip(forms, shifts))
                assert all((word & v).bit_count() % 2 == 0 for v in constrained[:-1])
                assert (word & constrained[-1]).bit_count() % 2 == (z-1) % 2
                failed = []
                for i, (a, b, c) in enumerate(forms):
                    if physical:
                        wrong = not word & b and bool(word & a) == bool(word & c)
                    else:
                        wrong = not word & (a | b | c)
                    if wrong:
                        failed.append(i)
                assert failed == [j]
                stats["essential affine-cover members"] += 1
    for c in (Fraction(7, 8), Fraction(7, 45), Fraction(7, 150), Fraction(7, 15*49154)):
        for scale in (1024, 4096, 32768, 2**28):
            k = scale
            cutoff = k//4
            t = int(c*cutoff/8)
            p = t
            h = int(c*cutoff/4)
            assert t+3*cutoff <= k and 1+c*(cutoff//2+1)-t-p >= h
            if t and scale <= 4096:
                assert overlap_price(4*k, h, t, Fraction(3, 4)) <= (1-Fraction(h, 16*k))**t
            stats["restriction and dense-equation budgets"] += 1
    return stats


if __name__ == "__main__":
    print("Brouwer covers independently enumerated in three dimensions", affine_covers(), flush=True)
    print("Literal block fibers and their independent signed form ranks", physical_ranks(), flush=True)
    print("Smallest covers on an ordinary negative and its native section", exact_cover_search(), flush=True)
    print("Sharp essential covers and surviving-state prices", sharp_covers_and_prices(), flush=True)
