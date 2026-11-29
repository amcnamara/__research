"""Direct row, finite Gibbs, and polynomial-bit-precision controls for the indexed ring."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, print_native
from succinct_signed_packets_for_circuit_acceptance import (
    PacketRing, block_weights, factors, recover_count, score_constants,
)
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def passes(clause, word):
    return any((word>>(abs(v)-1)&1)==(v>0) for v in clause)


def literal_weights(stats):
    temperatures = (Fraction(1,2),Fraction(2,3),Fraction(1,1<<256))
    actual = {}
    for mode in ("raw","bare","decorated"):
        if mode=="raw":
            for t in temperatures:
                actual[mode,t] = [t]+[Fraction(1)]*7
            continue
        _,total,blocks = print_native([(1,2,3)],mode=="decorated")
        masks = literal_masks(blocks[0])
        for t in temperatures:
            actual[mode,t] = []
        for word in range(8):
            at_anchors = []
            for a in (0,1):
                histogram = Counter()
                for private in range(1<<(total-4)):
                    full = word | (a<<3) | (private<<4)
                    histogram[sum(not(full&pos) and full&neg==neg for pos,neg in masks)] += 1
                    stats["literal private assignment energies"] += 1
                at_anchors.append(histogram)
            assert at_anchors[0]==at_anchors[1]
            for t in temperatures:
                value = sum(count*t**exponent for exponent,count in at_anchors[0].items())
                assert value==block_weights(mode,t)[word]
                actual[mode,t].append(value)
    return actual


def multiply(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def transfer_from_actual_source(ring, weights):
    """Close the original cycle by conditioning the two shared endpoint bits of every cell."""
    transfer = [[1,0],[0,1]]
    for cell in range(ring.cells):
        local = [[0,0],[0,0]]
        clauses = [ring.source_row(16*cell+j) for j in range(16)]
        for x,xnext,v,w,link in product(range(2),repeat=5):
            name = 4*cell+1
            values = {name:x,name+1:v,name+2:w,name+3:link,4*((cell+1)%ring.cells)+1:xnext}
            mass = 1
            for row in clauses:
                truth = sum((values[abs(lit)]^(lit<0))<<j for j,lit in enumerate(row))
                mass *= weights[truth]
            local[x][xnext] += mass
        transfer = multiply(transfer,local)
    return transfer[0][0]+transfer[1][1]


def all_printers(stats, weights):
    cold = Fraction(1,1<<256)
    for m in range(3):
        k = 1<<m
        for predicate in range(1<<k):
            ring = PacketRing(m,lambda y: predicate>>y&1)
            source = [ring.source_row(j) for j in range(ring.rows)]
            minimum = 7*k+predicate.bit_count()
            assert sum(not passes(row,0) for row in source) == minimum
            assert 32*minimum>3*ring.rows
            degree = Counter(abs(v) for row in source for v in row)
            assert set(degree)==set(range(1,ring.sites+1)) and max(degree.values())==24
            for mode in ("raw","bare","decorated"):
                if mode != "raw":
                    dec = mode=="decorated"
                    root,total,blocks = print_native(source,dec)
                    width = 25 if dec else 19
                    for a in (0,1):
                        word = lift_word(source,0,dec,a,False)
                        assert all(ring.optimal_bit(j,dec,a)==(word>>(j-1)&1) for j in range(1,total+1))
                        assert sum(not passes(c,word) for group in blocks for c in group)==minimum
                        stats["optimal numbered bit addresses"] += total
                    for j,group in enumerate(blocks):
                        assert all(ring.native_row(j*width+t,dec)==c for t,c in enumerate(group))
                        stats["independently printed signed native rows"] += len(group)
                # At the cold rational perform a full transfer on both constant one-seed circuits.
                for t in ((Fraction(1,2),Fraction(2,3),cold) if m==0 else (Fraction(1,2),)):
                    table = weights[mode,t]
                    base, ratio = factors(table)
                    honest = transfer_from_actual_source(ring,table)
                    assert honest == base**ring.cells * ratio**(k-predicate.bit_count())
                    stats["complete free-parent partition contractions"] += 1


def precision(stats):
    t=Fraction(1,1<<256)
    for mode, exponent, base_exponent in (("raw",253,-508),("bare",250,-408),("decorated",251,-392)):
        base,ratio = factors(block_weights(mode,t))
        assert (1<<exponent)<=ratio<(1<<(exponent+1))
        assert Fraction(2)**base_exponent <= base < Fraction(2)**(base_exponent+1)
        assert Fraction(1,64) < t*ratio < Fraction(1,7)
        stats["cold base, ratio and atom enclosures"] += 3
        for m in (0,3,17,53,97,256,512):
            k=1<<m
            for atom in (False,True):
                with localcontext() as ctx:
                    ctx.prec=110+m//3
                    offset,step = score_constants(m,mode,atom)
                    for s in sorted({0,1,k//2,max(0,k//2-1),k-1,k,comb(m,m//2)}):
                        for error in (Decimal(-1),Decimal(0),Decimal(1)):
                            supplied = offset+step*s+error
                            assert recover_count(m,mode,supplied,atom)==s
                            stats["count reconstructions from log scores"] += 1
            # Large addresses are used as binary integers; no full graph allocation is involved.
            ring = PacketRing(m,lambda y: (y.bit_count()%3)==1)
            rng=Random(402+m)
            for dec in (False,True):
                size = ring.rows*(25 if dec else 19)
                total = ring.sites+1+(13 if dec else 10)*ring.rows
                for j in [0,size-1]+[rng.randrange(size) for _ in range(12)]:
                    row = ring.native_row(j,dec)
                    assert len(set(map(abs,row)))==3 and all(1<=abs(v)<=total for v in row)
                    for lit in row:
                        assert ring.optimal_bit(abs(lit),dec) in (0,1)
                    stats["large binary-index native rows"] += 1


def main():
    stats = Counter()
    tables = literal_weights(stats)
    all_printers(stats,tables)
    precision(stats)
    for key,value in stats.items():
        print(value,key)


if __name__=="__main__":
    main()
