"""Exact missing-private-sign prices and a literal block-query interface on both printers."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from check_recover_old_clauses_from_robust_reprints import print_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from native_reprint_of_robust_matching_losses import reprinted_clauses
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from word_maps_for_anonymous_robust_reprints import AnonymousWordMaps, MINIMUM_COUNTS, optimum_private_probability


def one_block():
    checks = 0
    for decorated in (False, True):
        anchor, last, (rows,) = print_native(((-1,2,-3),), decorated)
        masks = literal_masks(rows)
        counts = MINIMUM_COUNTS[len(rows)]
        for boundary, a in product(range(8), range(2)):
            pinned = boundary | a << (anchor-1)
            j = (boundary ^ 5).bit_count()
            optimum = int(j==0)
            number = sum(loss(masks, pinned | (r << anchor))==optimum for r in range(1<<(last-anchor)))
            assert number == counts[j]
            checks += 1 << (last-anchor)
    return checks


def subset_prices():
    checks = 0
    for side, width in ((19,10),(25,13)):
        for s in (1,2,3):
            for incorrect in range(s+1):
                clauses = (0,2,2,2)*incorrect+(1,1,1,3)*(s-incorrect)
                counts = [MINIMUM_COUNTS[side][j] for j in clauses]
                for u in range(4*s+1):
                    products = [prod(c) for c in combinations(counts,u)]
                    ref = Fraction(max(products), 1 << (width*u))
                    assert optimum_private_probability(s,incorrect,side,u)==ref
                    checks += len(products)
    return checks


def public_fixture(decorated):
    lift = RobustMatchingLift([(-1,-2,-3)],13)
    full = AnonymousWordMaps(print_rows(reprinted_clauses(lift),2*lift.fibers,decorated,1031))
    original = full.blocks
    shared = set(full.raw.base) | {original.anchor}
    def redacted():
        stream = iter(original.data)
        for row in zip(stream,stream,stream,strict=True):
            yield tuple(x if abs(x) in shared else abs(x) for x in row)
    public = AnonymousWordMaps(redacted())
    assert full.source == public.source
    old = {v:1 for v in public.raw.input_names}
    attained = full.encode(old)
    raw = public.raw.encode(old)
    baseline = 4*public.source.gates+2*public.raw.old_loss(old)
    assert original.loss(attained) == baseline
    blocks = public.blocks
    checks = 0
    def j_at(root):
        return sum(raw[abs(x)] ^ (x<0) for x in blocks.forbidden[root])
    ordered = sorted(blocks.block_rows, key=lambda r: MINIMUM_COUNTS[blocks.block_size][j_at(r)], reverse=True)
    cases = ((2,True), (len(ordered)//2,False))
    for unread, forced in cases:
        missing = set(ordered[:unread])
        seen = set()
        expected_roots = iter(root for root in blocks.block_rows if root in missing)
        class GroundChoice:
            def getrandbits(self, width):
                sites = blocks.private[next(expected_roots)]
                assert len(sites) == width
                return sum(attained[v]<<j for j,v in enumerate(sites))
        def query(indices):
            assert len(indices) == blocks.block_size and seen.isdisjoint(indices)
            seen.update(indices)
            return original.original_signs(indices)
        output = public.encode(old, unread=unread, read_signs=query,
                               rng=GroundChoice() if forced else Random(724))
        if forced:
            assert next(expected_roots,None) is None
            assert output == attained and original.loss(output) == baseline
        else:
            assert public.round(output)==old
        assert len(seen) == (len(ordered)-unread)*blocks.block_size
        for root in missing:
            assert all(i//3 not in seen for i in blocks.block_rows[root])
        for root in set(ordered)-missing:
            assert all(i//3 in seen for i in blocks.block_rows[root])
            assert all(output[v]==attained[v] for v in blocks.private[root])
        checks += len(seen)
    return blocks.printed_rows, checks


if __name__ == '__main__':
    print('Literal minimum private fills',one_block(),flush=True)
    print('Exhaustive unread subsets',subset_prices(),flush=True)
    for d in (False,True):
        print('Erased private signs, real oracle and returned words',d,public_fixture(d),flush=True)
