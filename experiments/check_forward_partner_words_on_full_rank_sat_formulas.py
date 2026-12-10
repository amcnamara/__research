"""Compare forward-only and supplied-inverse readouts on the original signed SAT clauses."""
from fractions import Fraction
from functools import cache
from itertools import permutations
from random import Random

from acquiring_merged_sat_words_from_damaged_quadratic_phases import MergedQuadraticReader
from check_merged_phase_reports_on_signed_sat_formulas import MergedFile
from check_returned_two_phase_words_on_received_sat_formulas import literal_check, old_probe, permuted, raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from forward_partners_for_high_rank_merged_sat_reports import ForwardPartnerReader
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula
from received_two_phase_sat_shift_formulas import paired_quadratic, permutation


class PartnerFile:
    def __init__(self, clauses, *, damaged):
        self.source = MergedFile(clauses, 'clean')
        self.width = self.source.width
        self.half = self.width // 2
        self.fiber = 1 << self.half
        self.damaged = damaged
        self.first_bit = self.source.core.base.first_bit
        self.low_quadratic = cache(lambda x: paired_quadratic(x, self.half))
        self.second_slope = cache(lambda u: permutation(u, self.width, inverse=True))

    def second_bit(self, u, v):
        if self.damaged and v.bit_count() == 1:
            return 0
        return (self.second_slope(u) & v).bit_count() % 2 ^ self.low_quadratic(v & (self.fiber-1))

    def complete(self, primary):
        _, word = self.source.core.complete(primary)
        return literal_check(self.source.clauses,word), word

    def raw_first_word(self):
        """Use the registered public slope permutation and only the pristine first signs."""
        reads = 0
        def first(x,y):
            nonlocal reads
            reads += 1
            return self.first_bit(x,y)
        value = first(0,0)
        slope = sum((value ^ first(1 << i, 0)) << i for i in range(self.width))
        b = permutation(slope,self.width,inverse=True)
        a = sum(first(0,b ^ permutation(1 << i,self.width,inverse=True)) << i for i in range(self.width))
        return (a,b), reads


def exact_report_mass(read):
    if not read.damaged:
        return Fraction(1)
    k, m = read.half, read.fiber
    return (Fraction((m-k)**2, m*m) + k*Fraction((m-1)**2, m*m) + m-k-1) / m


def direct_law(read):
    n = 1 << read.width
    g = [[1 - 2*read.first_bit(x,y) for x in range(n)] for y in range(n)]
    d = [[1 - 2*read.second_bit(u,v) for v in range(n)] for u in range(n)]
    return {ab: amp**2 for ab, amp in full_gate_amplitudes(g,d).items() if amp}


def run_case(width, first, high, seed, *, damaged, inconsistent=False):
    half, n = width // 2, 1 << width
    b = ((1 << half) + 1) * high
    raw = permuted(two_address_formula(width,first,b,[(-1,2)],corrupt=inconsistent), seed)
    read = PartnerFile(raw, damaged=damaged)
    actual_primary, first_calls = read.raw_first_word()
    assert actual_primary == (first,b) and first_calls == 2*width+1
    structural, _ = read.complete(old_probe(read.source.core.base))
    raw_cost, _ = read.complete(actual_primary)
    stale, _ = read.complete(old_probe(read))
    assert raw_cost == structural == int(inconsistent) and (stale > structural if damaged else stale == structural)
    second_rows = [1 << j for j in range(half,width)]
    first_rows = [1 << j for j in range(width)]
    cap = MergedQuadraticReader(width,read.first_bit,read.second_bit,0)
    empty = cap.merged_labels(second_rows, 0, lambda _: (first_rows, 0), Fraction(3,4), 0, 0,
                              Random(2315), ordinary_incidence=1, first_image_cap=2)
    assert not empty
    mass = exact_report_mass(read)
    if width == 8:
        law = direct_law(read)
        assert sum(v for (a,bb),v in law.items() if (a, bb >> half) == (first,high)) == mass
    assert mass >= Fraction(3,4)
    rows = [(w,0) for w in first_rows] + [(0,t) for t in second_rows]
    for supplied in (False,True):
        reader = ForwardPartnerReader(width,read.first_bit,read.second_bit)
        inv = (lambda u: permutation(u,width,inverse=True) ^ b) if supplied else None
        labels = reader.joint_labels(rows,0,Fraction(3,4),Random(83582),inverse=inv)
        assert labels == {first | (high << width)}
        observed = next(iter(labels))
        primaries = (observed % n, (observed >> width) * ((1 << half) + 1))
        cost, word = read.complete(primaries)
        assert cost == literal_check(raw,word) == int(inconsistent)
        print('forward partner',width,len(raw),raw_digest(raw),'erased',damaged,'supplied inverse',supplied,
              'mass',mass,'returned',primaries,'literal',cost,'word length',len(word)-1,'cap labels',len(empty),
              'stale',stale,'raw/structural',raw_cost,structural,'first-only calls',first_calls,
              dict(reader.reads),dict(reader.tables.reads),flush=True)


def null_product():
    width = 6
    reader = ForwardPartnerReader(width,lambda x,y: (x&y).bit_count()%2,lambda u,v: 0)
    rng = Random(673519)
    values = [reader.sample_character(3,0,1/8,1/32,rng) for _ in range(12)]
    assert values == [0]*12 and reader.reads['unmatched product lists'] == 12
    print('zero partner coefficient', len(values),dict(reader.reads),dict(reader.tables.reads),flush=True)


def inverse_sign_control():
    n = 8
    correct = [0] * (n//2 + 1)
    total = 0
    for p in permutations(range(n)):
        true_sign_bit = p.index(0) & 1
        for t in range(n//2 + 1):
            # Query t even positions and guess odd on a full sequence of misses.
            prediction = int(all(p[2*i] != 0 for i in range(t)))
            correct[t] += prediction == true_sign_bit
        total += 1
    rates = [Fraction(count,total) for count in correct]
    assert rates == [Fraction(1,2) + Fraction(t,n) for t in range(n//2 + 1)]
    print('absolute pre-final sign',total,'permutations','full-slope accuracy',rates,flush=True)


def same_report():
    m, a, p = 8, 158, 7
    reads = [PartnerFile(permuted(two_address_formula(m,a,17*p ^ change,[(-1,2)]),521489),damaged=False)
             for change in (0,1)]
    laws = [direct_law(read) for read in reads]
    assert laws[0] == laws[1] and len(laws[0]) == 16
    for i,read in enumerate(reads):
        candidate, calls = read.raw_first_word()
        exact, _ = read.complete(candidate)
        repeated, _ = read.complete((a,17*p))
        assert exact == 0 and ((repeated > 0) if i else (repeated == 0))
        print('identical measured law',i,raw_digest(read.source.clauses),calls,exact,repeated,flush=True)


def succinct_full_rank():
    width, half = 40, 20
    low_mask = (1 << half) - 1
    a, b = 0x5A3DBF75C1, 0x392AB93CF0
    keys = (0xF6771, 0x42A39, 0xC4B7F, 0x854BD)
    def round_word(x,k):
        return ((x * k) ^ (x >> 7) ^ ((x << 9) & low_mask)) & low_mask
    @cache
    def permute(x):
        l, r = x >> half, x & low_mask
        for key in keys:
            l, r = r, l ^ round_word(r,key)
        return (l << half) | r
    @cache
    def unpermute(x):
        l, r = x >> half, x & low_mask
        for key in reversed(keys):
            l, r = r ^ round_word(l,key), l
        return (l << half) | r
    def g(x,y):
        return ((x ^ a) & permute(y ^ b)).bit_count() % 2
    def d(u,v):
        q = (v & (v >> 1) & 0x55555).bit_count() % 2
        return q ^ ((unpermute(u) & v).bit_count() % 2)
    reader = ForwardPartnerReader(width,g,d)
    rows = [(1 << i,0) for i in range(width)] + [(0,1 << i) for i in range(half,width)]
    flip = 0x514126A5DEF00EA
    labels = reader.joint_labels(rows,flip,Fraction(1),Random(715938))
    assert labels == {(a | ((b >> half) << width)) ^ flip}
    assert reader.reads['Walsh product lists'] == 0 and reader.reads['supplied inverse calls'] == 0
    assert sum(reader.tables.reads.values()) < (1 << width)
    print('succinct rank',width,'low refinements',1 << half,'reported bits',len(rows),
          'single offset label',hex(next(iter(labels))),dict(reader.reads),dict(reader.tables.reads),flush=True)


if __name__ == '__main__':
    run_case(8,158,7,521489,damaged=True)
    run_case(8,158,7,521489,damaged=False)
    null_product()
    inverse_sign_control()
    same_report()
    run_case(12,2935,51,649352,damaged=True)
    run_case(8,157,12,521918,damaged=True,inconsistent=True)
    succinct_full_rank()
