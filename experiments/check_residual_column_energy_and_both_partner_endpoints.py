"""Exact checks on sparse exceptional energy, signed cross terms and a loose count bound."""
from fractions import Fraction
from itertools import combinations
from math import ceil
from random import Random

from check_masked_partners_on_high_rank_mixed_sat_words import MixedHighFile
from check_returned_two_phase_words_on_received_sat_formulas import literal_check, permuted, raw_digest
from high_rank_mixed_sat_reports_after_column_energy_separation import EnergySeparatedReports, separating_cube
from quantum_source_fingerprint import character, fwht
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula


def cube_and_cross_controls():
    tested = 0
    for u in range(8):
        others = sorted(set(range(8))-{u})
        for q in range(8):
            for removed in combinations(others,q):
                probes = separating_cube(3,u,removed)
                assert len(probes) <= max(1,2*q) and len(set(probes)) == len(probes)
                for v in removed:
                    assert sum(character(x,u ^ v) for x in probes) == 0
                tested += 1
    print('separating probe sets',tested,flush=True)
    raw = permuted(two_address_formula(8,158,119,[(-1,2)]),521489)
    for negated in (False,True):
        r = MixedHighFile(raw,conflict=False,negate=negated)
        n = 1 << r.width
        middle = fwht(1-2*r.first_bit(x,y) for x in range(n) for y in range(n))
        signed = [c*(1-2*r.second_bit(i//n,i%n)) for i,c in enumerate(middle)]
        full = fwht(signed)
        regular = fwht(v if i//n not in r.plane else 0 for i,v in enumerate(signed))
        sites = [158*n+7*16+j for j in range(16)]
        sums = tuple(Fraction(sum(x[i]*y[i] for i in sites),n**6)
                     for x,y in ((full,full),(regular,full),(regular,regular)))
        assert sums == (Fraction(29 if negated else 37,128),Fraction(15 if negated else 17,64),Fraction(1,4))
        print('both-endpoint price',raw_digest(raw),negated,sums,flush=True)


def loose_bound():
    raw = permuted(two_address_formula(8,158,119,[(-1,2)]),521489)
    r = MixedHighFile(raw,conflict=True)
    q, rho = 5, Fraction(1,4)
    first, second = [1 << i for i in range(8)], [1 << i for i in range(4,8)]
    for census in (False,True):
        prog = EnergySeparatedReports(8,r.first_bit,r.second_bit)
        mask = prog.acquire(q,1,rho,Fraction(1,64),Random(29104),use_complete_first=census)
        labels = prog.high_labels(mask,first,second,rho,1,Random(92013))
        if census:
            assert mask.method == 'complete first census' and mask.columns == r.plane
            assert (158,7) in labels and r.complete_full((158,7))[0] == 0
        else:
            assert mask.method == 'residual energy' and len(mask.columns) == 132
            assert mask.certified == r.plane and mask.unseen_weight > 0 and not labels
        print('loose input bound',q,census,mask.method,len(prog.stages),len(mask.columns),mask.union_bound,
              'unseen bound',mask.unseen_weight,'labels',len(labels),'first scans',dict(prog.finder.tables.reads),flush=True)
    prog = EnergySeparatedReports(8,r.first_bit,r.second_bit)
    def first_map(c):
        return (first,0) if c&1 else ([3],0)
    mask,labels = prog.conditional_labels(second,0,first_map,rho,1,q,Random(11137),quadratic_errors=(0,0))
    scored = {}
    for z,c in labels:
        cost,word = r.complete_full((z,c)) if c&1 else r.complete_report((z,c))
        assert cost == literal_check(raw,word)
        scored[z,c] = cost
    assert min(scored.values()) == scored[158,7] == 0 and any(c == 6 for z,c in scored)
    print('combined actual entry',mask.method,sorted(scored.items()),flush=True)


def rare_rows():
    # A compact actual sign family. At y=1,3,5, three planes intersect at u=2.
    # All their other columns are distinct even values. The ordinary diagonal uses odd columns.
    pairs = {1:(4,8), 3:(16,32), 5:(64,128)}
    for width in (8,96):
        n = 1 << width
        def first(x,y):
            if y in pairs:
                j,k = pairs[y]
                return ((x&2).bit_count()%2) ^ (((x&j).bit_count()%2) & ((x&k).bit_count()%2))
            return ((x&y).bit_count()%2) if y&1 else 0
        def second(u,v):
            return ((u&v).bit_count()%2) if u&1 else 0
        residual = Fraction(3,4*n)
        error = Fraction(1,2*n)
        probability = Fraction(n//2-2,n)**2
        if width == 8:
            g = [[Fraction(s,n) for s in fwht(1-2*first(x,y) for x in range(n))] for y in range(n)]
            assert sum(row[2]**2 for row in g)/n == residual
            def moment(omit):
                total = Fraction()
                for u in range(n):
                    other = u ^ 4
                    if u in omit or other in omit:
                        continue
                    # The even products are one and the odd products have displacement four.
                    d = 4 if u&1 else 0
                    assert all((second(u,v) ^ second(other,v)) == ((v&d).bit_count()%2) for v in range(n))
                    total += sum(g[y][u]*g[y^d][other] for y in range(n))
                return total/n
            assert moment({0}) - moment({0,2}) == error
            initial = fwht(1-2*first(x,y) for x in range(n) for y in range(n))
            amp = sum(c*(1-2*second(i//n,i%n)) for i,c in enumerate(initial))
            assert Fraction(amp,n**3)**2 == probability
        floor = Fraction(1,32)
        pool = ceil(4/(floor/(64*4))**2)
        if width == 96:
            assert 4096*pool*residual <= floor**2 and probability > Fraction(1,8)
        print('rare genuine signing',width,'hidden low weight',residual,'second endpoint discrepancy',error,
              'complete (0,0) mass',probability,'fits conservative budget',4096*pool*residual <= floor**2,flush=True)


if __name__ == '__main__':
    cube_and_cross_controls()
    loose_bound()
    rare_rows()
