"""Verify the first finite restoration and fill complete decoded SAT words."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from check_shared_first_sites_on_numbered_parallel_sat_cells import conserved, raw_input, source_with_shared_sites
from finite_packing_of_shared_bank_sat_words import (
    budget, cheapest_patterns, conditional_shells, finite, finite_packing, limiting, verify,
)
from received_shared_sites_on_three_parallel_sat_cells import SharedSiteWords, mask


EXPECTED = [
    ("272008527/536870912","35128317/67108864"),
    ("165711549/268435456","334429101/536870912"),
    ("638311299/1073741824","83590335/134217728"),
    ("172309797/268435456","88645887/134217728"),
    ("491959517/805306368","513736415/805306368"),
    ("86251731/134217728","91989177/134217728"),
    ("543061255/805306368","2273823211/3221225472"),
    ("86251731/134217728","45553791/67108864"),
    ("715564717/1073741824","186563737/268435456"),
    ("86251731/134217728","45307831/67108864"),
]


def exact_values():
    past = []
    for n, row in enumerate(EXPECTED,1):
        values = tuple(finite(15,0,p,n) for p in (0,1))
        assert values == tuple(map(Fraction,row))
        past.append(values)
        print("cells, maximum allowed integer shell sum, sharp passing probabilities",n,budget(n),values,flush=True)
    assert [next(n for n,v in enumerate(past,1) if 3*v[p]>=2) for p in (0,1)] == [7,6]
    assert all(3*past[n-1][0]<2 for n in [8,9,10])
    limits = [[limiting(15,h,p) for p in (0,1)] for h in (0,6)]
    assert limits == [
        [Fraction(2219866797,3162505216),Fraction(289652739,395313152)],
        [Fraction(4017865057,6325010432),Fraction(8205392321,12650020864)],
    ]
    assert max(limits[1]) < Fraction(2,3) < min(limits[0])
    print("limiting sharp probabilities by overlap",limits,flush=True)


def verify_paths():
    rng = Random(971)
    checks = 0
    for n in range(1,8):
        for _ in range(12):
            support = sorted(rng.sample(range(16),5))
            prices = [Fraction(rng.randrange(12), rng.randrange(1,7)) for _ in range(16)]
            expected = {}
            for pattern in combinations_with_replacement(support,n):
                total = sum(pattern)
                if total <= budget(n):
                    v = sum(prices[z] for z in pattern)
                    expected[total] = min(expected.get(total,v),v)
            actual = {sum(t):v for v,t in cheapest_patterns(prices,support,n)}
            assert actual == expected
            checks += len(actual)
    for p in (0,1):
        counts = conditional_shells(15,0,8,0,p)
        for n in (6,7):
            numeric = finite_packing(counts,n)
            exact = finite_packing(counts,n,True)
            assert exact[0] == numeric[0]
            try:
                verify(counts,n,(0,)*16,numeric[2])
            except ValueError:
                pass
            else:
                raise AssertionError("accepted free prices on an attainable passing path")
    print("independently enumerated reachable sum prices and four exact backend comparisons",checks,flush=True)


def physical_growth(cells,second_shared,decorated):
    raw = printed(source_with_shared_sites(15,second_shared,cells=cells),decorated)
    addresses = tuple(range(len(raw.rows)))
    cutoff = Fraction(45*11*cells,16)
    report = []
    for p in (0,1):
        start,incoming = raw_input(raw,p,cells)
        read = SharedSiteWords(raw.printed,iter(addresses),incoming,expected_cells=None)
        assert len(read.cells) == cells and sorted(read.h) == [second_shared,15] and read.p == p
        assert read.pins.bit_count() == 90 and cost(raw,incoming) == start
        rng = Random(1168)
        passing = Fraction()
        witnesses = {}
        for a in range(read.h[0]+1):
            for b in range(read.h[1]+1):
                law = read.conditional_law(a,b)
                passing += comb(read.h[0],a)*comb(read.h[1],b)*sum(w for t,w in law.items() if 5*sum(t)<cutoff)
                shared = mask(read.common[0][:a]+read.common[1][:b])
                for t,w in law.items():
                    verdict = 5*sum(t) < cutoff
                    if w>0 and verdict not in witnesses:
                        loss,word = read.fill(shared,t,rng)
                        conserved(read,word)
                        assert loss == cost(raw,word) and (loss < cutoff) == verdict
                        witnesses[verdict] = loss
        assert len(witnesses)==2 and passing/2**29 == finite(15,second_shared,p,cells)
        direct,word = read.signed_word()
        conserved(read,word)
        assert cost(raw,word) == direct == 0
        draws = []
        for _ in range(4):
            loss,word = read.draw(rng)
            conserved(read,word)
            assert cost(raw,word) == loss
            draws.append(loss)
        if cells == 16 and p == 1 and second_shared == 0:
            shared_bank, = [s for s in read.common if s]
            loss,word = read.fill(mask(shared_bank[:7]),(6,)*13+(7,)*3,rng)
            conserved(read,word)
            assert cost(raw,word) == loss == cutoff == 495 and budget(16)==98
            print("strict equality on complete 176-pivot word",decorated,loss,flush=True)
        report.append((p,start,direct,passing/2**29,witnesses,draws))
    print("native finite growth",cells,second_shared,decorated,len(raw.printed),checksum(raw.printed),report,flush=True)
    return report


if __name__ == "__main__":
    exact_values()
    verify_paths()
    for n,h in ((6,0),(7,0),(8,0),(7,6),(16,0)):
        assert physical_growth(n,h,False) == physical_growth(n,h,True)
