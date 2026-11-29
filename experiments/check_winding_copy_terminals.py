"""Exact controls for ternary copy terminals and the two connected source promises."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native


def ternary_controls():
    tested = 0
    # The four complementary products must be graphical degrees on K4.
    # Enumerate all integer terminal tables at three levels, including zeros.
    for weights in product(range(3), repeat=8):
        products = [weights[x] * weights[7-x] for x in range(4)]
        if sum(weights) == 0 or 2 * max(products) > sum(products):
            continue
        a, b = weights[0], weights[7]
        assert (sum(weights)-a-b)**2 >= 4*a*b
        tested += 1
    return tested


def conditional_trees():
    rng = Random(617)
    for _ in range(48):
        # Different binary equality/unary factors at every unanimous prefix.
        # Each branch probability is a square, so roots are rational here.
        roots = [Fraction(1)]
        for _ in range(6):
            children = []
            for root in roots:
                p = Fraction(rng.randint(1, 19), 20)
                children.extend((root*p, root*(1-p)))
            roots = children
        assert sum(roots) == 1
        if all(roots):
            assert sum(Fraction(1, 64**2)/r**2 for r in roots) >= 64
    for k in range(1, 11):
        for fixed in range(k+1):
            labels = 1 << fixed
            # Each chart fixes the first 'fixed' labels, splits every other
            # triple into a fair equality pair and an independent fair bit.
            report_mass = Fraction(1, labels * 4**(k-fixed))
            assert (2**k) * Fraction(1, 4**k) / report_mass == 2**k // labels


def local_printer(decorated, anchor_bit):
    anchor, last, blocks = print_native([(1, 2, 3)], decorated)
    masks = literal_masks(blocks[0])
    masses, enumerated = {}, 0
    for raw in range(8):
        hist = Counter()
        for private in range(1 << (last-anchor)):
            word = raw | (anchor_bit << (anchor-1)) | (private << anchor)
            hist[loss(masks, word)] += 1
        # Common denominator 2^(256 times the number of printed rows).
        masses[raw] = sum(c << (256*(len(masks)-j)) for j,c in hist.items())
        enumerated += sum(hist.values())
    for ordinary in (True, False):
        false_corners = [4,5,6,7]*2 if ordinary else list(range(8))
        for y in (0,1):
            entries = []
            for payload in range(4):
                raw = payload | (y << 2)
                # Positive-literal truth word is raw XOR the forbidden corner.
                entries.append(prod(masses[raw ^ corner] for corner in false_corners))
                old_loss = false_corners.count(raw)
                assert old_loss == (2*y if ordinary else 1)
            assert len(set(entries)) == 1
    return enumerated


def connected_sources():
    n = 11
    edges = [(i,(i+d)%n) for i in range(n) for d in range(1,5)]
    assert len({tuple(sorted(e)) for e in edges}) == 4*n
    assert set(Counter(v for e in edges for v in e).values()) == {8}
    checks = 0
    for far in (False, True):
        clauses = []
        for k,(i,j) in enumerate(edges):
            for corner in (range(8) if far else [4,5,6,7]*2):
                sites = (i+1,j+1,n+k+1)
                clauses.append(tuple(-v if corner >> b & 1 else v for b,v in enumerate(sites)))
        masks = literal_masks(clauses)
        for payload in range(1 << n):
            assert loss(masks,payload) == (len(edges) if far else 0)
            checks += 1
        for decorated in (False,True):
            _,_,blocks = print_native(clauses,decorated)
            assert sum(map(len,blocks)) == len(clauses)*(25 if decorated else 19)
    return checks


if __name__ == "__main__":
    ternary = ternary_controls()
    conditional_trees()
    private = sum(local_printer(d,a) for d in (False,True) for a in (0,1))
    source = connected_sources()
    print(f"{ternary} feasible ternary tables, 48 conditional trees, 65 sharp menu costs")
    print(f"{private} literal clause fillings and {source} connected payload words passed")
