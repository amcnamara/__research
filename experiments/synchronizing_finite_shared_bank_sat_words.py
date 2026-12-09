"""Use two finite block sizes to fill one growing word on the same fifteen shared SAT sites."""

import json
from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path

from finite_packing_of_shared_bank_sat_words import average, budget, conditional_shells, finite_packing, verify
from received_shared_sites_on_three_parallel_sat_cells import (
    SharedSiteWords, complete_shell_law, mask, weighted_choice,
)


def block_sizes(cells,p):
    base = 6 if p else 11
    if cells < base:
        return [cells]
    copies,remainder = divmod(cells-base,base)
    return [base]*copies+[base+remainder]


@cache
def certificate_rows():
    path = Path(__file__).with_name("shared_bank_sat_packing_certificates.json")
    rows = {}
    for p,a,n,scale,prices,masses in json.loads(path.read_text()):
        counts = conditional_shells(15,0,a,0,p)
        key = counts,n
        row = scale,prices,masses
        if scale <= 0 or (key in rows and rows[key] != row):
            raise ValueError("inconsistent conditional packing certificate")
        rows[key] = row
    return rows


@cache
def registered_packing(counts,cells):
    support = [z for z,w in enumerate(counts) if w]
    if cells*max(support) <= budget(cells) or cells*min(support) > budget(cells):
        return finite_packing(counts,cells)
    scale,raw_prices,masses = certificate_rows()[counts,cells]
    prices = [Fraction(x,scale) for x in raw_prices]
    used = {tuple(int(c,16) for c in key):Fraction(x,scale) for key,x in masses.items()}
    return verify(counts,cells,prices,used)


def compatible_price(first,second,p):
    def both(counts):
        return min(registered_packing(counts,n)[0] for n in {first,second})
    return average(15,0,p,both)


class SynchronizedBankWords:
    def __init__(self,printed,addresses,incoming):
        self.reader = SharedSiteWords(printed,addresses,incoming,expected_cells=None)
        if len(self.reader.cells) > 1 and sorted(self.reader.h) != [0,15]:
            raise ValueError("the growing constructor needs a full shared first bank and private remaining sites")
        self.sizes = block_sizes(len(self.reader.cells),self.reader.p)

    def draw(self,rng,*,independent=False):
        read = self.reader
        shared = read.draw_shared(rng)
        a,b = [(shared & mask(s)).bit_count() for s in read.common]
        counts = conditional_shells(*read.h,a,b,read.p)
        laws = {}
        chances = {}
        for n in sorted(set(self.sizes)):
            packing = registered_packing(counts,n)
            laws[n] = complete_shell_law(counts,n,packing)
            chances[n] = Fraction(packing[0],sum(counts))
        scale = lcm(*(q.denominator for q in chances.values()))
        phase = None if independent else Fraction(rng.randrange(scale),scale)
        shell_path = []
        flags = []
        for n in self.sizes:
            choice = Fraction(rng.randrange(scale),scale) if independent else phase
            good = choice < chances[n]
            table = {t:w for t,w in laws[n].items() if (sum(t) <= budget(n)) == good}
            block = list(weighted_choice(table,rng))
            rng.shuffle(block)
            shell_path.extend(block)
            flags.append(good)
        loss,word = read.fill(shared,shell_path,rng)
        if all(flags) and 16*loss >= 45*11*len(read.cells):
            raise ArithmeticError("compatible passing blocks did not give a passing native word")
        return loss,word,tuple(flags)
