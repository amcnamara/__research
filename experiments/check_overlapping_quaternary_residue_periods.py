"""Check regular inverse maps on overlapping digit blocks and their literal cycle prints."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_boolean_formulas_in_one_quaternary_tree import native_scores, score
from check_printed_four_atom_residue_periods import native_cycle_print
from learning_quaternary_witness_codes import QuaternaryGroup
from lifting_periods_of_quaternary_residue_tables import (
    OverlappingForestLaw, OverlappingResidueLaw, PeriodicForestLaw, PeriodicResidueLaw,
)
from recovering_quaternary_addition_from_signed_packets import signed_packet
from solving_one_quaternary_tree_with_shared_leaf_labels import AlignedForestSource


DIGITS = range(4)
CELL = ((0,0,1,10), (0,0,13,14), (0,3,8,15), (0,0,3,11), (0,3,4,10))


def pair_partitions(indices):
    if not indices:
        yield ()
        return
    first, *rest = indices
    for parts in pair_partitions(rest):
        yield ((first,), *parts)
    for j, second in enumerate(rest):
        for parts in pair_partitions(rest[:j] + rest[j+1:]):
            yield ((first,second), *parts)


def product_tables(copies):
    return [tuple(x << (4*i) for x in row) for i in range(copies) for row in CELL]


def even_rows(width, tables):
    return [tuple(x << width for x in row) for row in tables]


def original_fibers(group, rows):
    fibers = defaultdict(set)
    for word in product(DIGITS, repeat=len(rows)):
        total = 0
        for d,row in zip(word,rows):
            total = group.multiply(total,row[d])
        fibers[total].add(word)
    return fibers


def regular_inverse():
    group = QuaternaryGroup(4)
    rows = even_rows(4,CELL)
    fibers = original_fibers(group,rows)
    assert len(fibers) == 16
    tested = 0
    for target,words in fibers.items():
        law = OverlappingResidueLaw(4,rows,target)
        assert law.quotient_size == 1 and law.count == len(words) == 64
        actual = Counter(law.repair_rank(rank) for rank in range(law.quotient.count))
        assert set(actual) == words and set(actual.values()) == {16}
        tested += sum(actual.values())
    assert not OverlappingResidueLaw(4,rows,1).count
    sizes = Counter(PeriodicResidueLaw(4,rows,0,blocks=p).quotient_size
                    for p in pair_partitions(list(range(5))))
    assert sum(sizes.values()) == 26 and min(sizes) == 4
    return tested, dict(sorted(sizes.items()))


def varied_fibers():
    rng = Random(107)
    checks = 0
    for width in (1,2,3):
        group = QuaternaryGroup(width)
        for case in range(5):
            rows = [[rng.randrange(group.N) for _ in DIGITS] for _ in range(4)]
            if case % 2 == 0:
                rows[1] = [group.multiply(rows[1][0],i) for i in range(4)] if width == 1 else [0]*4
            fibers = original_fibers(group,rows)
            for target in range(group.N):
                law = OverlappingResidueLaw(width,rows,target,max_block=1+case%3)
                actual = Counter(law.repair_rank(rank) for rank in range(law.quotient.count))
                assert law.count == len(fibers[target]) and set(actual) == fibers[target]
                assert all(n == law.subgroup.size for n in actual.values())
                checks += 1
    return checks


def native_four_tables(width, tables):
    """Place the second entry by complementing one virtual input's high literal."""
    virtual = []
    owners = []
    for index,(zero,a,b,c) in enumerate(tables):
        assert zero == 0
        virtual.append((b,c))
        owners.append((index,False))
        if a:
            virtual.append((0,a))
            owners.append((index,True))
    rows,_,_ = native_cycle_print(width,virtual)
    def rename(lit):
        old = abs(lit)-1
        reg,bit = divmod(old,2)
        negative = lit < 0
        if reg < len(owners):
            target,flip = owners[reg]
            name = 2*target+bit+1
            negative ^= flip and bit == 1
        else:
            name = old+1-2*(len(owners)-len(tables))
        return -name if negative else name
    return tuple(tuple(map(rename,row)) for row in rows)


def strict_products():
    rng = Random(670)
    results = []
    for copies in (1,2,4):
        width = 4*copies
        tables = product_tables(copies)
        law = OverlappingResidueLaw(width,even_rows(width,tables),0)
        assert law.quotient_size == 1 and law.subgroup.size == 16**copies
        assert law.count == 64**copies
        if copies > 2:
            continue
        rows = list(native_four_tables(width,tables))
        rows = [tuple(rng.sample(row,3)) for row in rows]
        rng.shuffle(rows)
        native = OverlappingForestLaw(rows)
        assert len(native.roots) == width and not native.padding
        assert native.residual.quotient_size == 1 and native.residual.subgroup.size == 16**copies
        assert native.count == 64**copies * 4**(width+2)
        words = [native.witness(),*(native.draw(rng) for _ in range(5))]
        for word in words:
            residue = 0
            for i,row in enumerate(tables):
                residue ^= row[(word >> (2*i)) & 3]
            assert residue == 0 and not score(rows,word,native.names)
        physical = native_scores(rows,words[-1],0) if copies == 1 else 0
        results.append((copies,len(rows),native.count,len(rows)*len(words),physical))
    return results


def native_marked_paths():
    results = []
    for r in (3,5):
        pairs = [(3,1),*((1<<i,(1<<(i+1))^1) for i in range(1,r)),(1<<r,1)]
        rows,_,_ = native_cycle_print(r+1,pairs)
        base = AlignedForestSource(rows)
        labels = [e for e in base.free if max(base.registers[e]) <= 2*len(pairs)]
        blocks = [labels,*((e,) for e in base.free if e not in labels)]
        full = PeriodicForestLaw(rows,blocks=blocks)
        local = OverlappingForestLaw(rows,max_block=2)
        assert len(labels) == r+1 and len(base.roots) == r+1
        assert full.residual.subgroup.size == 2 and local.residual.subgroup.size == 1
        assert full.residual.quotient_size * 2 == local.residual.quotient_size == 1 << (r+1)
        hist = Counter()
        for digits in product(DIGITS, repeat=len(pairs)):
            residue = 0
            for d,(a,b) in zip(digits,pairs):
                residue ^= (0,0,a,b)[d]
            hist[residue] += 1
        assert all(count == hist[z^1] for z,count in hist.items())
        assert local.count == full.count == hist[0]*4**(r+3)
        for word in (local.witness(),full.unrank(0),full.unrank(full.count-1)):
            assert not score(rows,word,base.names)
        results.append((r,len(rows),local.residual.quotient_size,local.count))
    return results


def exclusion_control():
    ports = ((1,2),(3,4),(5,6))
    (_,rows),width = signed_packet(ports,(0,1,2),(tuple(DIGITS),)*3,6)
    law = OverlappingForestLaw(rows)
    words = {w for w in range(1 << width) if score(rows,w,width) == 0}
    assert law.count == len(words) == 16 and law.witness() in words
    assert law.witness(excluded=words | {-1,1<<width}) is None
    for w in words:
        assert law.witness(excluded=(words-{w}) | {-1,1<<width}) == w
    return len(words)


if __name__ == "__main__":
    print("repaired ranks and all fixed pair partitions",regular_inverse(),flush=True)
    print("all-target regular maps with repeats and order-four residues",varied_fibers(),flush=True)
    print("native strict products, count, literal and microscopic scores",strict_products(),flush=True)
    print("native minimally global marked paths",native_marked_paths(),flush=True)
    print("original named-word exclusions",exclusion_control(),flush=True)
