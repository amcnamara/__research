"""Subcubic permutation hosts with unbounded shared scope and compact pinned parity."""

from bisect import bisect_left
from itertools import combinations, permutations
from math import comb, factorial
from random import Random

from matching_parity_prefixes_for_overlapping_hall_source_layers import TypedLayerSelector
from prefix_parities_from_overlapping_terms_and_decomposable_circuits import (
    ArithmeticSelector, fold, named_word, relation, word_from_circuit, word_from_terms,
)
from random_access_five_lane_hall_words import word_size


def path_layers(n, allowed):
    """Replace each vertex of K_n,n by an odd path with its ports at positions 0,2,... ."""
    layers = [[], []]
    for shore in (0, 1):
        for v in range(n):
            base = n*n+(shore*n+v)*(2*n-2)
            for pos in range(2*n-1):
                sites = []
                if pos:
                    sites.append(base+pos-1)
                if pos < 2*n-2:
                    sites.append(base+pos)
                allowed_external = True
                external = None
                if pos % 2 == 0:
                    j = pos//2
                    ext = v*n+j if shore == 0 else j*n+v
                    external = len(sites)
                    sites.append(ext)
                    allowed_external = shore == 1 or bool(allowed >> ext & 1)
                table = sum(1 << (1 << i) for i in range(len(sites))
                            if i != external or allowed_external)
                layers[(shore+pos) % 2].append((tuple(sites), table))
    return layers


def extension(n, perm):
    answer = sum(1 << (n*i+j) for i, j in enumerate(perm))
    opposite = [0]*n
    for i, j in enumerate(perm):
        opposite[j] = i
    for s, selected in enumerate((perm, opposite)):
        for i, j in enumerate(selected):
            base = n*n+(s*n+i)*(2*n-2)
            for k in range(2*n-2):
                if (k < 2*j and k % 2 == 0) or (k > 2*j and k % 2 == 1):
                    answer |= 1 << (base+k)
    return answer


def old_descriptor(width, layers):
    c = ArithmeticSelector(width)
    products = []
    for layer in layers:
        local = []
        for sites, table in layer:
            def truth(bits):
                word = sum(x << i for i, x in enumerate(bits))
                return (table >> word) & 1
            local.append(relation(c, sites, truth))
        products.append(fold(c, "and", local))
    c.join("and", *products)
    return c


def finite():
    matrices = whole_assignments = prefixes = 0
    for n in (2, 3):
        m = 5*n*n-4*n
        full = (1 << (n*n))-1
        complete = [extension(n, p) for p in permutations(range(n))]
        for allowed in range(full+1):
            words = sorted(x for x in complete if x & full & ~allowed == 0)
            src = TypedLayerSelector(m, *path_layers(n, allowed))
            assert src.prefix(1 << m) == len(words) % 2
            for k in [0, 1 << m, *(x+1 for x in words)]:
                assert src.prefix(k) == (bisect_left(words, k) & 1)
                prefixes += 1
            if n == 2:
                assert [x for x in range(1 << m) if src.value(x)] == words
                whole_assignments += 1 << m
            matrices += 1
        all_layers = path_layers(n, full)
        old = old_descriptor(m, all_layers)
        assert len(old.overlaps) == 1 and old.boundary(len(old.nodes)-1).bit_count() == m
        try:
            word_from_circuit(old, boundary_cap=3)
        except ValueError:
            pass
        else:
            raise AssertionError("The supplied product has a larger shared boundary")
        # On a short explicit minterm list the previous reader really does work.
        _, listed = word_from_terms(m, [((1 << m)-1, x) for x in complete], overlap_cap=1)
        _, new = TypedLayerSelector(m, *all_layers).physical_word()
        assert listed.bit(2) == new.bit(2) and listed.bit(9) == new.bit(9)
    print("Allowed matrices, all small full-layer assignments, exact prefix comparisons",
          matrices, whole_assignments, prefixes, flush=True)


def rectangle_minor(n):
    d = n//2
    sets = list(combinations(range(n), d))
    # Retain one fixed partial injection per column set at the first d rows; use
    # the complementary columns for the canonical injection on all remaining rows.
    cols = set(range(n))
    for i, inside in enumerate(sets):
        for j, other in enumerate(sets):
            assignment = list(inside)+sorted(cols-set(other))
            assert (len(set(assignment)) == n) == (i == j)
    return len(sets)


def growing():
    rng = Random(23534)
    for n in (4, 6, 8):
        width = 5*n*n-4*n
        scope = (1 << (n*n))-1
        dense = scope ^ sum(1 << (i*n+i) for i in range(n))
        complete = [extension(n, p) for p in permutations(range(n))]
        rank = rectangle_minor(n)
        assert rank == comb(n, n//2) and len(complete) == factorial(n)
        for delete_one in (False, True):
            allowed = dense ^ (2*int(delete_one))
            admissible = sorted(x for x in complete if not x & scope & ~allowed)
            layers = path_layers(n, allowed)
            src = TypedLayerSelector(width, *layers)
            old = old_descriptor(width, layers)
            assert len(old.overlaps) == 1
            shared = old.boundary(len(old.nodes)-1).bit_count()
            assert shared == width
            assert len(src.charts) == 1 and all(len(s) <= 3 for s, _ in src.factors)
            assert all(src.value(x) for x in admissible[::1+len(admissible)//18])
            for _ in range(24):
                stop = rng.randrange(1 << width)
                assert src.prefix(stop) == (bisect_left(admissible, stop) & 1)
            board, acquired = src.physical_word()
            _, granted = named_word(width, src.value, lambda k: bisect_left(admissible, k) & 1)
            names = [1, 2, 9, word_size(board.side),
                     *(rng.randrange(1, word_size(board.side)+1) for _ in range(32))]
            assert all(acquired.bit(i) == granted.bit(i) for i in names)
            assert acquired.bit(2) == 1-delete_one
            print("Base side, one removed edge, joint models, shared bits, binary rank minor,",
                  "determinant vertices, protected pair and physical address width",
                  n, delete_one, len(admissible), shared, rank, len(src.charts[0].internal),
                  (acquired.bit(2), acquired.bit(9)), word_size(board.side).bit_length(), flush=True)


if __name__ == "__main__":
    finite()
    growing()
