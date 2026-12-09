"""Test all finite bases and actual two-block sums under independent and shared phase draws."""

from collections import defaultdict
from fractions import Fraction
from math import comb
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from check_shared_first_sites_on_numbered_parallel_sat_cells import conserved, raw_input, source_with_shared_sites
from finite_packing_of_shared_bank_sat_words import budget, conditional_shells
from received_shared_sites_on_three_parallel_sat_cells import complete_shell_law
from synchronizing_finite_shared_bank_sat_words import (
    SynchronizedBankWords, block_sizes, certificate_rows, compatible_price, registered_packing,
)


def fixed_bases():
    assert len(certificate_rows()) == 277
    for counts,n in certificate_rows():
        registered_packing(counts,n)
    for p,base,low in ((0,11,"1253024861/1879048192"),(1,6,"45307831/67108864")):
        prices = [compatible_price(base,r,p) for r in range(base,2*base)]
        assert min(prices) == Fraction(low) > Fraction(2,3)
        for n in range(base,2001):
            sizes = block_sizes(n,p)
            assert sum(sizes)==n and all(base <= s < 2*base for s in sizes)
            assert all(s==base for s in sizes[:-1])
        print("parity, base and remainders, guaranteed joint passing prices",p,base,prices,flush=True)
    print("distinct exact conditional packing certificates",len(certificate_rows()),flush=True)


def conditional_sum_law(counts,n):
    total = sum(counts)
    law = complete_shell_law(counts,n,registered_packing(counts,n))
    values = defaultdict(Fraction)
    for t,w in law.items():
        values[sum(t)] += w/total
    return values


def compare_phases(first,second,p):
    rates = [Fraction() for _ in range(4)]
    for a in range(16):
        counts = conditional_shells(15,0,a,0,p)
        prob = Fraction(comb(15,a)*sum(counts),2**29)
        left,right = [conditional_sum_law(counts,n) for n in (first,second)]
        u = sum(v for z,v in left.items() if z <= budget(first))
        v = sum(w for z,w in right.items() if z <= budget(second))
        rates[0] += prob*u*v
        rates[1] += prob*min(u,v)
        aligned = {(True,True):min(u,v), (True,False):max(0,u-v),
                   (False,True):max(0,v-u), (False,False):1-max(u,v)}
        for x,wx in left.items():
            for y,wy in right.items():
                if x+y > budget(first+second):
                    continue
                good_x,good_y = x <= budget(first), y <= budget(second)
                rates[2] += prob*wx*wy
                rates[3] += prob*wx*wy*aligned[good_x,good_y]/((u if good_x else 1-u)*(v if good_y else 1-v))
    assert rates[0] <= rates[2] and rates[1] <= rates[3]
    print("independent and synchronized both-pass, then true aggregate verdict",
          first,second,p,rates,[float(x) for x in rates],flush=True)
    return rates


def native_blocks(n,p,decorated):
    raw = printed(source_with_shared_sites(15,0,cells=n),decorated)
    start,incoming = raw_input(raw,p,n)
    constructor = SynchronizedBankWords(raw.printed,range(len(raw.rows)),incoming)
    assert constructor.reader.p == p and len(constructor.sizes)==2
    direct,word = constructor.reader.signed_word()
    conserved(constructor.reader,word)
    assert cost(raw,incoming) == start and cost(raw,word) == direct == 0
    rng = Random(603331)
    samples = []
    for independent in (False,True):
        for _ in range(4):
            loss,word,flags = constructor.draw(rng,independent=independent)
            conserved(constructor.reader,word)
            assert cost(raw,word) == loss and (all(flags) == (16*loss < 495*n))
            samples.append((independent,flags,loss))
    print("received block sizes, parity, layout, clauses, sha256, initial, direct and draws",
          constructor.sizes,p,decorated,len(raw.printed),checksum(raw.printed),start,direct,samples,flush=True)
    return start,direct,samples


if __name__ == "__main__":
    fixed_bases()
    for n,p in ((26,0),(16,1)):
        rates = compare_phases(*block_sizes(n,p),p)
        assert rates[0] == rates[2] < Fraction(2,3) < rates[3] == rates[1]
        assert native_blocks(n,p,False) == native_blocks(n,p,True)
