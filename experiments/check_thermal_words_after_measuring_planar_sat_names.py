"""All conditional energy multiplicities and the actual cold and positive-gap numbered words."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from check_cyclic_interfaces_on_the_original_planar_sat_source import port_tuple
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds, make_law, partial_field
from check_named_parities_at_the_mixed_planar_sat_ring import test_ring
from check_odd_planar_reference_sectors_and_original_sat_words import old_temperature_weights
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from conditioned_cyclic_planar_sat_spin_words import ConditionalCyclicReference, assignment_syndrome
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import CyclicSpinLaw
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def literal_histograms():
    graph = joined_diamonds(3)
    field = partial_field(graph, set(range(4)), seam=37)
    law = make_law(CyclicSpinLaw,graph,field,Fraction(1,2))
    columns = (1,1) + (0,)*(law.N-2)
    hist, width = sector_histograms(law, columns, 1)
    bits = law.N+1
    edge_tables = []
    for j in range(len(law.ends)):
        z = (field >> (law.n+12*j)) & 4095
        cases = []
        for a,b in product((0,1),repeat=2):
            counts = Counter(local_prices(z,a,b))
            cases.append(sum(c << (bits*(e+12+4*z.bit_count())) for e,c in counts.items()))
        edge_tables.append(cases)
    joined = law.join
    parts = []
    inner = set()
    for i,piece in enumerate(joined.pieces):
        partial = defaultdict(int)
        pos = {v:j for j,v in enumerate(piece.nodes)}
        for local in range(1 << len(piece.nodes)):
            old = sum(((local >> j)&1) << v for j,v in enumerate(piece.nodes))
            degree = sum((1+4*((field >> v)&1))*(1-((local >> j)&1)) for v,j in pos.items())
            mass = 1 << (bits*degree)
            for j in joined.internal[i]:
                inner.add(j)
                u,v = law.ends[j]
                mass *= edge_tables[j][2*((old>>u)&1)+((old>>v)&1)]
            partial[port_tuple(joined, old)[i]] += mass
        parts.append(partial)
    packed = [0,0]
    for states in product(*(p.keys() for p in parts)):
        old = sum(((state >> j)&1) << v for state,part in zip(states,joined.pieces,strict=True)
                  for v,j in part.port_index.items())
        mass = prod(p[state] for p,state in zip(parts,states,strict=True))
        for j,(u,v) in enumerate(law.ends):
            if j not in inner:
                mass *= edge_tables[j][2*((old>>u)&1)+((old>>v)&1)]
        packed[(old&3).bit_count()&1] += mass
    shift = law.N+4*field.bit_count()
    for s, distribution in enumerate(hist):
        assert sum(n << (bits*(e+shift)) for e,n in distribution.items()) == packed[s]
        assert sum(distribution.values()) == 1 << (law.N-1)
    print("old width, all exact sector levels and ranges",width,
          [(len(h),min(h),max(h)) for h in hist],flush=True)


class ForcedThermalTrial:
    def __init__(self, conditional, proposals):
        q = conditional.law.q
        self.ground_arm = conditional.g*q.denominator
        self.total = self.ground_arm+conditional.fiber.logical_count*q.numerator
        self.proposals = iter(proposals)
        self.choices = 0

    def randrange(self, ceiling):
        if ceiling == self.total:
            self.choices += 1
            return self.ground_arm
        return 0

    def getrandbits(self, size):
        return next(self.proposals)


def original_words(decorated):
    case, receiver, warm_ref, pins, evidence, warm_fiber, trellis = test_ring(decorated)
    warm = ConditionalCyclicReference(receiver,pins,evidence,weight=warm_ref.weight)
    assert (warm.floor,warm.g) == (-240,2221210803600)
    # The whole-bundle check becomes an old-bit check in this fixture only.
    assert all(not col for col in warm_fiber.columns[warm.law.n:])
    weights = old_temperature_weights(warm.law)
    expected = sum(w for x,w in enumerate(weights)
                   if assignment_syndrome(warm_fiber.columns,x) == warm_fiber.target)
    scale = warm_fiber.lift_count * warm_ref.weight**(warm_ref.loss_shift+warm.law.floor)
    assert expected*scale == trellis.partition == warm.relative_partition(Fraction(1,100))
    single = ConditionalCyclicReference(receiver,pins,evidence[1:3],weight=warm_ref.weight)
    assert (single.floor,single.g) == (-241,105378373008) and len(single.fiber.logical) == 0
    assert single.relative_partition(Fraction(1,100)) == sum(weights)*scale
    print("full measured vs unmeasured warm probability including both individual probes",
          float(trellis.partition / (4*single.relative_partition(Fraction(1,100)))),flush=True)

    R = 2*warm.law.N + 31
    w = grid_weight(COLD_CELL)
    cold = ConditionalCyclicReference(receiver,pins,evidence,weight=w**R)
    q = cold.law.q
    assert cold.ref.repeats == 1 and cold.g == warm.g
    raw_min, raw_count = cold.law.floor,cold.law.g
    low = raw_count / (q*(cold.g + cold.fiber.logical_count*q))
    high = (raw_count + (1 << cold.law.N)*q) / (q*cold.g)
    power = low.numerator.bit_length()-low.denominator.bit_length()
    while (1 << power) > low:
        power -= 1
    assert 1 << power < low <= high < 1 << (power+1)
    assert cold.relative_partition(Fraction(1,100)) == cold.fiber.lift_count*cold.ref.weight**(
        cold.ref.loss_shift+cold.floor)*cold.g

    first = cold.logical_draw(Random(82519))
    assert cold.law.energy(first) == cold.floor
    gaps = [(cold.law.energy(first^(1<<v))-cold.floor,v) for v in range(cold.law.N)
            if not cold.fiber.columns[v] and cold.law.energy(first^(1<<v)) > cold.floor]
    gap,v = min(gaps)
    hot = first ^ (1 << v)
    tape = ForcedThermalTrial(cold,(first,hot))
    assert cold.logical_draw(tape) == hot and tape.choices == 2
    prices = ObservedFramePrices.received(receiver)
    words, short, repeated = [], [], []
    for j,x in enumerate((first,hot)):
        named = cold.fiber.lift(x,Random(80061+j))
        cost, word = receiver.native.complete(named)
        assert case.from_physical(word) == named and all(word[i]==p for i,p in pins.items())
        assert all(sum(word[v] for v in names)%2 == target for names,target in evidence)
        assert literal_loss(case.native.printed,word,set(word)) == cost
        a,b,c = prices.prices(named).actual
        assert a+b+c == cost
        words.append(word)
        short.append(cost)
        repeated.append(R*(a+b)+c)
    P, sites, clauses, scores = checked_repeated_words(receiver.native,receiver.fibers.pinned,R,words)
    assert tuple(repeated) == scores and P == 389310
    print("registered conditional, layout, R, P, individual gates, clauses, gap, short/true costs,"
          " floor(log2 whole-bundle filtering trials)",
          decorated,R,P,sites,clauses,gap,short,scores,power,flush=True)


if __name__ == "__main__":
    literal_histograms()
    for layout in (False,True):
        original_words(layout)
