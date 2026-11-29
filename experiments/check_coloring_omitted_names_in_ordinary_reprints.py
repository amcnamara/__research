"""Check exact four-bin profiles after identifying omitted sites by color."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

from check_ordinary_clauses_on_signed_carry_orbits import corner_row
from check_reprinting_ordinary_loss_at_binary_rank import even_path, parity_star, profile
from check_winding_at_signed_five_row_junctions import conditional_atom
from reprinting_ordinary_loss_at_binary_rank import ColoredProfilePrint, OrdinaryRankPrint
from winding_at_signed_five_row_junctions import COLD


def clique_print(size):
    rows = []
    for edge,(a,b) in enumerate(combinations(range(1,size+1),2)):
        triple = (a,b,size+edge+1)
        rows.extend(corner_row(triple,j) for j in range(8) if j.bit_count()%2)
    return tuple(rows)


def all_words():
    rng = Random(19)
    cases = [((),2),(parity_star(1),6),(clique_print(3),7),(even_path(3),6)]
    # Complete neutral sign groups can become tautological or lose repeated literals under coloring.
    neutral = tuple(corner_row((2,4,7),c) for c in range(8))
    cases.append((parity_star(4)+neutral,9))
    for n in range(4,10):
        for _ in range(5):
            rows = []
            for j in range(rng.randrange(2,7)):
                triple = rng.sample(range(1,n+1),3)
                corner = rng.randrange(8)
                signs = [i for i in range(8) if (i^corner).bit_count()%2] if j%3 else range(8)
                rows.extend(corner_row(triple,i) for i in signs)
            cases.append((tuple(rows),n))
    checked = 0
    for rows,n in cases:
        law = ColoredProfilePrint(rows,names=n)
        colors = len(law.color_masks)
        assert law.conflicts <= law.rank and colors*(colors-1)//2 <= law.conflicts
        assert len(rows) == len(law.rows) and all(len(set(map(abs,row))) == 3 for row in law.rows)
        complete = set()
        for x in range(1 << n):
            y,v = law.compress(x)
            complete.add((y,v))
            assert law.lift(y,v) == x
            original = profile(rows,x)
            assert profile(law.rows,y) == law.truth_counts(y) == original
            checked += 1
        assert len(complete) == (1 << law.width)*(1 << len(law.free))
    return checked


def palette_controls():
    rng = Random(119)
    results = []
    for q in (3,7,16):
        original = clique_print(q)
        law = ColoredProfilePrint(original)
        rank = q*(q-1)//2
        assert law.rank == law.conflicts == rank
        assert law.section == list(range(q,q+rank))
        assert len(law.color_masks) == q and law.width == rank+q
        # An unrestricted recoding of the same independent triple parities fits at rank for r>=4.
        if rank >= 4:
            basis = [tuple(v for v in range(1,5) if v != j) for j in range(1,5)]
            basis += [(1,2,j) for j in range(5,rank+1)]
            compact = tuple(corner_row(triple,j) for triple in basis for j in range(8) if j.bit_count()%2)
            other = OrdinaryRankPrint(compact)
            assert other.rank == rank and len(compact) == len(original)
        for _ in range(12):
            x = rng.getrandbits(law.names)
            y,index = law.compress(x)
            assert law.lift(y,index) == x and profile(original,x) == profile(law.rows,y)
        results.append((q,rank,law.width,len(original)))
    star = ColoredProfilePrint(parity_star(128))
    assert (star.rank,star.names,star.width,star.conflicts) == (128,257,130,128)
    return results,(star.names,star.width)


def full_native_draws():
    rng = Random(731)
    original = parity_star(3)
    colored = ColoredProfilePrint(original)
    compact_model = OrdinaryRankPrint(colored.rows)
    draws = 0
    for dec in (False,True):
        for t in (Q(1,2),COLD):
            old_z,_ = colored.exact_native(t,dec,rng)
            for _ in range(3):
                small_z,small = compact_model.exact_native(t,dec,rng)
                assert small_z*(1 << len(colored.free)) == old_z
                y = sum(small[i] << (i-1) for i in range(1,colored.width+1))
                large = colored.complete_native(y,t,dec,rng)
                x = sum(large[i] << (i-1) for i in range(1,colored.names+1))
                assert colored.compress(x)[0] == y
                assert profile(original,x) == profile(colored.rows,y)
                conditional_atom(original,{v:large[v] for v in colored.used},large,dec,t)
                draws += 1
    return draws


if __name__ == "__main__":
    print("literal four-bin profiles and full inverse ranks",all_words(),flush=True)
    print("sharp fixed palettes and compressed growing star",palette_controls(),flush=True)
    print("full native transfers from actual compact physical draws",full_native_draws(),flush=True)
