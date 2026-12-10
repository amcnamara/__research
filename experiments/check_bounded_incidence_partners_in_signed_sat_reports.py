"""A five-incidence SAT signing whose forward unit slopes suppress one whole bit."""
from collections import Counter
from fractions import Fraction
from functools import cache
from random import Random

from check_forward_partner_words_on_full_rank_sat_formulas import PartnerFile, direct_law
from check_returned_two_phase_words_on_received_sat_formulas import old_probe, permuted, raw_digest
from forward_partners_for_high_rank_merged_sat_reports import ForwardPartnerReader
from quantum_source_fingerprint import character, fwht
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula


def five_incident():
    m, a, high = 8, 158, 7
    raw = permuted(two_address_formula(m,a,17*high,[(-1,2)]),521489)
    read = PartnerFile(raw,damaged=False)
    pristine = read.first_bit
    low_slope = cache(lambda y: pristine(1,y) ^ pristine(0,y))
    read.first_bit = lambda x,y: pristine(x,y) ^ ((x & 7) == 1 and low_slope(y))
    n = 1 << m
    incidence = Counter()
    for y in range(n):
        row = fwht(1 - 2*read.first_bit(x,y) for x in range(n))
        incidence.update(u for u, g in enumerate(row) if g)
        assert read.first_bit(0,y) == read.first_bit(1,y)
    assert set(incidence.values()) == {4,5}
    law = direct_law(read)
    mass = sum(v for (aa,b),v in law.items() if (aa,b >> 4) == (a,high))
    assert mass >= Fraction(49,64)
    rows = [(1 << i,0) for i in range(m)] + [(0,1 << i) for i in range(4,m)]
    def decoder(limit):
        return ForwardPartnerReader(m,read.first_bit,read.second_bit,incidence=limit)
    wrong = decoder(1)
    assert not wrong.joint_labels(rows,0,Fraction(3,4),Random(218660))
    active = decoder(5)
    labels = active.joint_labels(rows,0,Fraction(3,4),Random(218660))
    assert labels == {a | (high << m)}
    chosen = next(iter(labels))
    cost, _ = read.complete((chosen % n,17*(chosen >> m)))
    structural, _ = read.complete(old_probe(read.source.core.base))
    assert cost == structural == 0
    print('five-incidence full word',len(raw),raw_digest(raw),mass,Counter(incidence.values()),
          'singleton',dict(wrong.reads),dict(wrong.tables.reads),'bounded',dict(active.reads),
          dict(active.tables.reads),'actual/structural',cost,structural,flush=True)
    # Exercise the bounded forward term itself, independently of the small full-gate branch.
    rng = Random(15297841)
    trials = 32768
    for w,t in [(1,0),(3,16),(151,112),(70,32)]:
        exact = sum(character(w,aa)*character(t,b)*v for (aa,b),v in law.items())
        values = Counter(active.bounded_sample(w,t,1/32,1/32,rng) for _ in range(trials))
        observed = Fraction(sum(x*f for x,f in values.items()),trials)
        assert abs(exact - observed) < Fraction(1,12) and max(map(abs,values)) <= 8
        print('bounded forward terms',w,t,'exact',exact,'sample',observed,'range',min(values),max(values),flush=True)
    print('bounded term queries',dict(active.reads),dict(active.tables.reads),flush=True)
    branches = []
    def observed_first(c):
        branches.append(c)
        return ([1 << j for j in range(m)], c) if c & 1 else ([3], 1)
    choices = decoder(5).conditional_labels([1 << j for j in range(4,m)], 2, observed_first,
                                            Fraction(3,4), Random(36631))
    assert choices == {(a ^ (high ^ 2), high ^ 2)} and branches == [high ^ 2]
    print('received conditional readout', branches, sorted(choices),flush=True)


if __name__ == '__main__':
    five_incident()
