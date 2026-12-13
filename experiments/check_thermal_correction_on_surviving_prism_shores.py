"""Force a genuine positive-energy return and enumerate every sector on the same printed carrier."""

from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import impose
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference, sample_two_names


class TailTape(Random):
    """A legal deterministic random tape for a specific sparse branch, solely for testing."""
    def __init__(self, size, target_word):
        super().__init__(392030)
        self.size = size
        self.target_word = target_word
        self.steps = []

    def getrandbits(self, size):
        if size == self.size:
            self.steps.append("logical")
            return self.target_word
        return super().getrandbits(size)

    def randrange(self, n):
        if not self.steps:
            self.steps.append("tail")
            return n-1
        self.steps.append("accept")
        return 0


def finite_temperature(decorated):
    prism = nx.circular_ladder_graph(4)
    rich, _ = triangle_rich_cubic(prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=92572+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(759339)))
    colors = nx.bipartite.color(prism)
    x = sum(1 << v for v in prism if colors[v])
    for i,(u,v) in enumerate(prism.edges()):
        prices = local_prices(0, colors[u], colors[v])
        x |= prices.index(min(prices)) << (len(prism)+12*i)
    probe = next(v for v in prism if colors[v])
    triple = tuple(v for v in prism if v != probe)[:3]
    rows = [((i,), x>>i & 1) for i in rich if i != probe and i not in triple]
    rows.append((triple, sum(colors[v] for v in triple) % 2))
    obs, query = observed(case, rows, probe, 0)
    model = MeasuredShoreReference(reader, pins, obs)
    assert model.g == 1 and model.fiber.logical_count == 8
    assert model.law.q == grid_weight(COLD_CELL)
    free = sorted(set(rich) - {p for p,_,_ in model.fiber.logical})
    assert len(free) == 3
    seen = {}
    for assignment in product(range(2), repeat=len(free)):
        bits = sum(1<<i for i,b in zip(free,assignment) if b)
        logical = impose(bits, model.fiber.logical)
        word = model.fiber.lift(logical, Random(85982))
        physical = original_bits(reader, word)
        assert all(physical[v] == b for v,b in pins.items())
        assert all(physical[a]^physical[b] == c for (a,b),c in obs)
        actual = physical[query[0]] ^ physical[query[1]]
        assert actual == (case.logical(word) >> probe & 1)
        loss = sum(((mask & word).bit_count() % 2) ^ rhs for mask, rhs in case.fiber.records)
        seen[logical] = actual, loss
    baseline = min(loss for _,loss in seen.values())
    assert len(seen) == 8
    for logical, (_,loss) in seen.items():
        assert loss-baseline == model.law.energy(logical)-model.floor
    for q in (model.law.q, Fraction(1,2)):
        masses = [sum(q**(loss-baseline) for bit,loss in seen.values() if bit==a) for a in (0,1)]
        assert masses[0] == q*masses[1] and masses[0] > 0
        oracle = MeasuredShoreReference(reader, pins, obs, weight=q)
        floor, (lo, hi) = oracle.measured_pair(query)
        assert floor == 1 and lo <= 1/(1+q) < floor <= hi

    tail, = [y for y,(bit,loss) in seen.items() if not bit and loss == baseline+1]
    tape = TailTape(len(rich), tail)
    emitted = sample_two_names(case.native.printed,pins,obs,query,tape)
    assert tape.steps == ["tail","logical","accept"] and emitted[0] == emitted[1]
    assert model.measured_pair(query)[0] == 1
    print("layout, numbered rows, matching size, XOR/gaps, exact last-cell mass, forced sample",
          decorated,len(case.native.printed),len(obs),
          sorted((bit,loss-baseline) for bit,loss in seen.values()), 1/(1+model.law.q), emitted, flush=True)


if __name__ == "__main__":
    finite_temperature(False)
    finite_temperature(True)
