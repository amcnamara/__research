"""Uniformly average the actual conditional laws on old vertices of the ornamented print."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from random import Random

import networkx as nx
import numpy as np

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from synthesizing_pauli_clause_updates import parity


ORNAMENT = ((0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4))
INTERNAL = ((0,1),) + tuple((parent, start) for parent, start in ((0,2),(1,7))) + tuple(
    (u+start,v+start) for start in (2,7) for u,v in ORNAMENT)
# Endpoint index 2*u+v always uses u at path site 0 and v at site 1.
ENDS = tuple(product(range(2), repeat=2))


def pairs_selected(bits, edges):
    return sum((bits >> u) & (bits >> v) & 1 for u, v in edges)


@cache
def ornament_min(field, parent):
    histogram = Counter(-x.bit_count()-4*(x&field).bit_count() + 2*(
        parent*(x&1)+pairs_selected(x, ORNAMENT)) for x in range(32))
    floor = min(histogram)
    return floor, histogram[floor]


def edge_minima(field):
    table = []
    for u, v in ENDS:
        entries = Counter()
        for a, b in ENDS:
            ea, na = ornament_min((field >> 2) & 31, a)
            eb, nb = ornament_min((field >> 7) & 31, b)
            price = ea+eb - a*(1+4*(field&1)) - b*(1+4*((field>>1)&1)) + 2*(a*b+u*a+v*b)
            entries[price] += na*nb
        floor = min(entries)
        table.append((floor,entries[floor]))
    return tuple(table)


INTERIOR_BASE = tuple(-x.bit_count()+2*pairs_selected(x,INTERNAL) for x in range(4096))


def local_prices(field, u, v):
    return [base-4*(x&field).bit_count()+2*(u*(x&1)+v*((x>>1)&1))
            for x,base in enumerate(INTERIOR_BASE)]


def literal_edge_tables():
    # A second contraction reads the actual expanded H edge incidences. It
    # enumerates every spin and field mask in small batches, without splitting
    # off either five-site ornament.
    rich,_ = triangle_rich_cubic(nx.complete_graph(4))
    inside = set(range(4,16))
    edges = [(u-4,v-4) for u,v in rich.edges if u in inside and v in inside]
    assert {frozenset(e) for e in edges} == set(map(frozenset, INTERNAL))
    boundary = {v-4:u for u,v in rich.edges if u in (0,1) and v in inside}
    assert boundary == {0:0, 1:1}
    words = np.arange(4096, dtype=np.int16)
    sizes = np.array([x.bit_count() for x in range(4096)], dtype=np.int16)
    base = -sizes + 2*sum((words >> u) & (words >> v) & 1 for u,v in edges)
    for start in range(0,4096,32):
        fields = np.arange(start,start+32,dtype=np.int16)
        interior = base - 4*sizes[fields[:,None] & words]
        tables = [[] for _ in fields]
        for u,v in ENDS:
            prices = interior + 2*(u*(words&1)+v*((words>>1)&1))
            floors = prices.min(axis=1)
            counts = np.count_nonzero(prices == floors[:,None], axis=1)
            for i,(floor,ways) in enumerate(zip(floors,counts,strict=True)):
                tables[i].append((int(floor),int(ways)))
        for i, data in enumerate(tables):
            assert tuple(data) == edge_minima(start+i)
    print("independent literal old-edge/interior/field prices",4*4096**2,flush=True)


def field_classes():
    types = Counter()
    margins = Counter()
    for z in range(4096):
        data = edge_minima(z)
        floors = [e for e,_ in data]
        gauge = min(floors)
        divisor = gcd(*(m for _,m in data))
        signature = tuple((e-gauge,m//divisor) for e,m in data)
        types[signature] += 1
        margins[min(floors[2]-floors[0], floors[3]-floors[1]),
                min(floors[1]-floors[0], floors[3]-floors[2])] += 1
        if z in (0,3,4095) or z % 131 == 0:
            for i,(u,v) in enumerate(ENDS):
                values = local_prices(z,u,v)
                floor = min(values)
                assert data[i] == (floor,values.count(floor))
    assert edge_minima(3) == ((-12,1),(-10,1),(-10,1),(-8,1))
    assert margins == {(0,0):530,(0,1):247,(0,2):1024,(1,0):247,(1,1):169,
                       (1,2):247,(2,0):1024,(2,1):247,(2,2):361}
    assert len(types) == 64 and sum(types.values()) == 4096
    one_side = sum(margins[j,2] for j in range(3))
    favorable = one_side**3-margins[0,2]**3-3*margins[1,2]*margins[0,2]**2
    p = Fraction(favorable, 16*4096**3)
    assert p == Fraction(76171,33554432)
    print("four endpoint minima / ground multiplicities",edge_minima(3),
          "margin census",sorted(margins.items()),"closed-star field probability",p,flush=True)
    return tuple(types.items())


def joint_zero_temperature(types):
    # Three parallel old edges give three independent edge frames. Average the
    # within-frame endpoint probability, including its OWN normalization.
    accumulated = [Counter() for _ in range(3)]
    count = 0
    for i,j,k in combinations_with_replacement(range(len(types)),3):
        (a,ma),(b,mb),(c,mc) = (types[index] for index in (i,j,k))
        ways = ma*mb*mc * (1 if i==k else 3 if i==j or j==k else 6)
        levels = [a[s][0]+b[s][0]+c[s][0] for s in range(4)]
        populations = [a[s][1]*b[s][1]*c[s][1] for s in range(4)]
        for z in range(4):
            energy = [levels[s]-s.bit_count()-4*(s&z).bit_count() for s in range(4)]
            floor = min(energy)
            weights = [n if e==floor else 0 for e,n in zip(energy,populations,strict=True)]
            denom = sum(weights)
            good = weights[1]+weights[2],sum(weights[1:]),weights[1^z]+weights[2^z]
            for table,numer in zip(accumulated,good,strict=True):
                table[denom] += ways*numer
            count += ways
    assert count == 1<<38
    probs = [sum((Fraction(n,d) for d,n in table.items()),Fraction())/count for table in accumulated]
    w = grid_weight(COLD_CELL)
    error = (1<<38)*w**107
    assert error < Fraction(1,10**246)
    for p, decimal in zip(probs,(554288202677,777144101338,193487090399),strict=True):
        assert Fraction(decimal,10**12) < p-error <= p+error < Fraction(decimal+1,10**12)
    print("all normalized 38-field laws",count,"zero-temperature probabilities",
          [float(p) for p in probs],"registered positive-temperature error",float(error),flush=True)


def choose(weights, rng):
    scale = lcm(*(x.denominator for x in weights))
    integers = [int(x*scale) for x in weights]
    ticket = rng.randrange(sum(integers))
    for i,n in enumerate(integers):
        if ticket<n:
            return i
        ticket -= n
    raise ArithmeticError("incomplete finite distribution")


def sample_parallel(field, q, rng):
    edge_data = []
    endpoint_weights = [q**(-u-v-4*(u*(field&1)+v*((field>>1)&1))) for u,v in ENDS]
    for edge in range(3):
        z = (field >> (2+12*edge)) & 4095
        choices = []
        for i,(u,v) in enumerate(ENDS):
            cells = defaultdict(list)
            for word,e in enumerate(local_prices(z,u,v)):
                cells[e].append(word)
            energy = sorted(cells)
            weights = [q**e * len(cells[e]) for e in energy]
            endpoint_weights[i] *= sum(weights)
            choices.append((cells,energy,weights))
        edge_data.append(choices)
    address = choose(endpoint_weights,rng)
    u,v = ENDS[address]
    logical = u + 2*v
    for edge, options in enumerate(edge_data):
        cells,energy,weights = options[address]
        chosen = rng.choice(cells[energy[choose(weights,rng)]])
        logical |= chosen << (2+12*edge)
    return logical, [w/sum(endpoint_weights) for w in endpoint_weights]


def native_controls():
    old = nx.MultiGraph()
    old.add_edges_from([(0,1)]*3)
    rich,_ = triangle_rich_cubic(old)
    assert len(rich)==38 and nx.check_planarity(rich)[0] and set(dict(rich.degree).values())=={3}
    w = grid_weight(COLD_CELL)
    repeats = 8
    for decorated in (False,True):
        case = independent_set_print(rich,decorated,coupling=1,repeats=repeats,seed=9306+decorated)
        rng=Random(30678+decorated)
        # All named pinned coordinates are actually uniform and independent.
        frame = rng.getrandbits(case.fiber.sites)
        field = sum((parity(case.masks[38+3*v]&frame)^case.offsets[38+3*v]) << v for v in rich)
        logical, masses = sample_parallel(field, w**repeats, rng)
        named = frame
        for v in rich:
            if parity(named&case.masks[v]) ^ case.offsets[v] != (logical>>v)&1:
                named ^= case.masks[v] & -case.masks[v]
        assert named&case.fiber.pinned == frame&case.fiber.pinned
        assert case.logical(named) == case.logical(named^case.fiber.centers) == logical
        tri = 0
        for v in rich:
            p,c,d=[parity(named&case.masks[38+3*v+j])^case.offsets[38+3*v+j] for j in range(3)]
            tri += (p^c)+(1^c^d)+(d^p)
        formula = tri + repeats*(len(rich.edges)+2*field.bit_count()-logical.bit_count()
                                  -4*(logical&field).bit_count()+2*pairs_selected(logical,rich.edges))
        count = errors_at(case.fiber.records,named).bit_count()
        assert formula == count and sum(masses) == 1
        score, word = case.native.complete(named)
        assert case.from_physical(word) == named
        assert score == literal_loss(case.native.printed,word,set(word))
        print("actual uniform named frame and conditional draw",decorated,len(case.native.rows),
              count, logical&3, score, len(case.native.printed), flush=True)


def erased_checks():
    for q in (Fraction(1,3),Fraction(2,5),grid_weight(COLD_CELL)):
        changed = (3*q+q**3)/(1+3*q*q)
        for u,v in ENDS:
            mass = sum(q**((u==a)+(a==b)+(b==v)) for a,b in ENDS)
            assert mass == (1+3*q*q)*(changed if u==v else 1)
        assert Fraction(1,1+changed**3) > Fraction(1,2)


if __name__ == "__main__":
    literal_edge_tables()
    joint_zero_temperature(field_classes())
    erased_checks()
    native_controls()
