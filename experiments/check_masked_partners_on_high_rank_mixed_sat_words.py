"""Find and remove both endpoints of the exceptional bank on original-parity SAT inputs."""
from fractions import Fraction
from functools import cache
from random import Random

from check_forward_partner_words_on_full_rank_sat_formulas import direct_law
from check_mixed_column_mass_in_merged_sat_reports import MixedFile
from check_returned_two_phase_words_on_received_sat_formulas import literal_check, old_probe, permuted, raw_digest
from forward_partners_for_high_rank_merged_sat_reports import ForwardPartnerReader
from high_rank_mixed_sat_reports_after_column_energy_separation import EnergySeparatedReports
from quantum_source_fingerprint import character, fwht
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula
from received_two_phase_sat_shift_formulas import paired_quadratic, permutation


class MixedHighFile(MixedFile):
    def __init__(self, raw, *, conflict, negate=False, broken_units=False):
        super().__init__(raw,'clean',conflict=conflict,negate_plane=negate)
        self.broken_units = broken_units
        self.low_bit = cache(lambda y: self.core.base.first_bit(0,y) ^ self.core.base.first_bit(1,y))
        self.unit_differences = cache(self._unit_differences)
        self.reference_slope = cache(lambda u: permutation(u,self.width,inverse=True))
        self.low_quadratic = cache(lambda v: paired_quadratic(v,self.half))

    def first_bit(self,x,y):
        if not (y & 8):
            return super().first_bit(x,y)
        if self.broken_units == 'four':
            low = x & 15
            change = low.bit_count() == 1 and bool(self.unit_differences(y) & low)
            return self.core.base.first_bit(x,y) ^ change
        return self.core.base.first_bit(x,y) ^ (self.broken_units and x & 7 == 1 and self.low_bit(y))

    def _unit_differences(self,y):
        origin = self.core.base.first_bit(0,y)
        slope = sum((origin ^ self.core.base.first_bit(1 << j,y)) << j for j in range(4))
        return (slope ^ self.translation ^ 2) & 15

    def second_bit(self,u,v):
        if u in self.plane:
            return super().second_bit(u,v)
        return ((self.reference_slope(u) & v).bit_count()%2) ^ self.low_quadratic(v & (self.fiber-1))

    def complete_full(self,label):
        a, high = label
        _, word = self.core.complete((a,high*(self.fiber+1)))
        return literal_check(self.clauses, word),word


def exact_sectors(read, a, high, low):
    n,m = 1 << read.width, read.fiber
    columns = {}
    for u in read.plane:
        g = [0 if y&8 else sum(character(u,x)*(1-2*read.first_bit(x,y)) for x in range(8)) for y in range(n)]
        columns[u] = fwht(t*(1-2*read.second_bit(u,v)) for v,t in enumerate(fwht(g)))
    regular = fwht(1-2*paired_quadratic(v,read.half) for v in range(m))
    e, o, cross = Fraction(), Fraction(), Fraction()
    for b in range(m):
        exceptional = Fraction(sum(character(a,u)*col[high*m+b] for u,col in columns.items()),8*n*n)
        ordinary = Fraction(regular[b ^ low],2*m)
        e += exceptional**2
        o += ordinary**2
        cross += 2*exceptional*ordinary
    return e,o,cross


def trial(width, a, p, seed, *, conflict=True, negate=False, broken=False, inconsistent=False,
          replay_unmasked=True, specialized=True, prior_cap=True):
    n,m = 1 << width, 1 << (width//2)
    raw = permuted(two_address_formula(width,a,p*(m+1),[(-1,2)],corrupt=inconsistent),seed)
    read = MixedHighFile(raw,conflict=conflict,negate=negate,broken_units=broken)
    true = a,p
    rho = Fraction(1,10) if broken == 'four' else Fraction(1,8) if broken else Fraction(1,4) if conflict else Fraction(1,5)
    if not broken:
        parts = exact_sectors(read,a,p,p)
        assert parts[1] == Fraction(1,4)
        if conflict:
            assert parts == (0,Fraction(1,4),0)
    else:
        parts = None
    if width == 8:
        law = direct_law(read)
        mass = sum(v for (aa,b),v in law.items() if (aa,b >> read.half) == true)
        if parts is not None:
            assert mass == sum(parts)
    else:
        mass = sum(parts)
    assert mass >= rho
    first_rows = [1 << i for i in range(width)]
    second_rows = [1 << j for j in range(read.half,width)]
    incidence = 16 if broken == 'four' else 5 if broken else 1
    if broken == 'four':
        for y in range(n):
            unit = sum((read.first_bit(1 << j,y) ^ read.first_bit(0,y)) << j for j in range(4))
            assert unit == ((read.translation ^ 2) & 15)
    program = EnergySeparatedReports(width,read.first_bit,read.second_bit)
    mask = program.acquire(4,incidence,rho,Fraction(1,64),Random(829633))
    assert mask.certified == read.plane and mask.columns == mask.certified and not mask.unseen_weight
    labels = program.high_labels(mask,first_rows,second_rows,rho,incidence,Random(518953),exclusive_rows=specialized)
    losses = {c:read.complete_full(c)[0] for c in labels}
    assert losses[true] == min(losses.values()) == int(inconsistent)
    direct = old_probe(read.core.base)
    _, word = read.core.complete(direct)
    assert literal_check(raw,word) == int(inconsistent)
    _, stale_word = read.core.complete(old_probe(read))
    stale = literal_check(raw,stale_word)
    if prior_cap:
        old_finder = EnergySeparatedReports(width,read.first_bit,read.second_bit).finder
        ordinary_cap = old_finder.merged_labels(second_rows,0,lambda _: (first_rows,0),rho,0,4,
                                                 Random(71342),ordinary_incidence=incidence,first_image_cap=2)
        assert not ordinary_cap
    print('high mixed',width,len(raw),raw_digest(raw),'conflict/negate/broken',conflict,negate,broken,
          'mass',mass,'sectors',parts,'coarse thresholds',program.stages,'mask',sorted(mask.columns),
          'target floor',program.last_floor,'labels',len(labels),'actual',losses[true], 'structural',int(inconsistent),
          'stale units',stale,'cap-two tested',prior_cap,
          'mask reads',dict(program.finder.reads),dict(program.finder.tables.reads),
          'return reads',dict(program.last_reader.reads),dict(program.last_reader.tables.reads),flush=True)
    if replay_unmasked:
        previous = ForwardPartnerReader(width,read.first_bit,read.second_bit)
        both = [(w,0) for w in first_rows] + [(0,t) for t in second_rows]
        old = previous.joint_labels(both,0,rho,Random(518953))
        old_costs = {z: read.complete_full((z % n, z >> width))[0] for z in old}
        print('old unmasked singleton',len(old),min(old_costs.values(),default=None),
              dict(previous.reads),dict(previous.tables.reads),flush=True)
        if broken == 'four':
            assert not old
        if width == 8:
            finite = ForwardPartnerReader(width,read.first_bit,read.second_bit,incidence=max(2,incidence))
            dense = finite.joint_labels(both,0,rho,Random(518953))
            dense_costs = [read.complete_full((z % n,z >> width))[0] for z in dense]
            assert min(dense_costs) == int(inconsistent)
            print('old unmasked finite full gate',len(dense),min(dense_costs),dict(finite.tables.reads),flush=True)
    return program, labels, parts


if __name__ == '__main__':
    trial(8,158,7,521489)
    trial(8,158,7,521489,conflict=False,replay_unmasked=False,specialized=False,prior_cap=False)
    trial(8,158,7,521489,conflict=False,negate=True,replay_unmasked=False,specialized=False,prior_cap=False)
    trial(8,158,7,521489,broken=True,specialized=False,replay_unmasked=False)
    trial(8,158,7,521489,broken='four',specialized=False)
    trial(12,2935,51,649352,replay_unmasked=False,prior_cap=False)
