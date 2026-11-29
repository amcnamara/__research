"""Literal factors, mandatory component sums, insertion rates and printed draws."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import product
from random import Random

from aligned_record_pins_on_dense_laps import RecordEvidenceLaps
from check_aligned_record_pins_on_dense_laps import FourPhaseLaps, layout, native_control
from dense_lap_partition_count import seam_average
from four_phase_threshold_counts import phase_counts
from isolated_record_exceptions_on_dense_laps import (
    AnchoredComponents, EMPTY, IsolatedRecordLaps, LOCAL_CAP, SEPARATION,
    proposal_bound, rooted_first_moment, separated, unboosted_first_moment,
)


def rate_certificate():
    moment = rooted_first_moment()
    assert (8+14*LOCAL_CAP)*moment < F(1, 64)
    assert unboosted_first_moment() < F(1, 1 << 57)
    assert F(256, 7)**(LOCAL_CAP+1) > 1 << 518
    assert F(256, 7)**SEPARATION > 1 << 1036 and 2*LOCAL_CAP < SEPARATION
    for s in range(1, 2200):
        assert proposal_bound(s) <= F(16, 5)*F(256, 3125*31)**s
        if s > LOCAL_CAP:
            k = max(1, 2*(s-1)//SEPARATION)
            assert F(1, 1 << (14*s-518*k)) <= proposal_bound(s)


def open_monomials():
    law = FourPhaseLaps(layout(16, 73))
    tables = {}
    count = 0
    for v in range(law.n):
        for a, b in product(range(4), repeat=2):
            if a == b:
                continue
            hist = Counter()
            for flags in range(8):
                label = 8*b+flags
                if law.full_labels[v][label][1] & law.starts:
                    continue
                labels = [8*a]*law.n
                labels[v] = label
                bits, private = law.packed(labels)
                energy, hits = law.exponents(bits, private, "open")
                # Recover positions and factors independently from the literal predecessor.
                slow_energy = slow_hits = 0
                for i in range(law.length):
                    if i % law.n == 0:
                        continue
                    difference = (bits >> i) & 1
                    wall = difference == ((bits >> (i-1)) & 1)
                    slow_energy += 1 if wall else 2*(((private >> i) & 1) == difference)
                    slow_hits += i % law.n > 1 and not ((private >> (i-1)) & 3)
                assert (energy, hits) == (slow_energy, slow_hits)
                if not flags:
                    assert law.weight(bits, private, "open") >= F(1, 1 << 518)
                hist[energy, hits] += 1
                count += 1
            tables[v, a, b] = hist
    assert tables[0, 0, 1] == {(4,0):1, (4,2):2, (4,4):1, (6,2):1, (6,4):2, (6,6):1}
    assert tables[0, 1, 0] == {(4,0):4, (6,2):4}
    assert tables[0, 1, 2] == {(4,0):2, (4,2):2, (6,0):2, (6,2):2}
    v = law.order[0]//3
    assert tables[v, 1, 2] == {(3,0):1, (3,2):1, (5,2):1, (5,4):1}
    return count


def percolation_codes():
    law = FourPhaseLaps(layout(8, 869))
    total = 0
    for root in range(law.n):
        others = [v for v in range(law.n) if v != root]
        counts = Counter()
        for choices in product(range(2), repeat=len(others)):
            opened = {v for v, bit in zip(others, choices) if bit} | {root}
            seen = frontier = {root}
            while frontier:
                frontier = (opened-seen) & set().union(*(law.ports[v] for v in frontier))
                seen = seen | frontier
            counts[frozenset(seen)] += 4**(len(others)-sum(choices))
        for sites, num in counts.items():
            boundary = set().union(*(law.ports[v] for v in sites))-sites
            s, edges = len(sites), len(boundary)
            prob = F(num, 5**len(others))
            assert prob == F(4**edges, 5**(s-1+edges))
            assert prob/31**s >= proposal_bound(s)
            total += 1
        assert sum(counts.values()) == 5**len(others)
    return total


def decompose(gas, labels):
    support = {v for v, a in enumerate(labels) if a != gas.baseline}
    state = set()
    while support:
        site = support.pop()
        component = frontier = {site}
        while frontier:
            frontier = support & set().union(*(gas.ports[v] for v in frontier))
            component = component | frontier
            support.difference_update(frontier)
        piece = tuple((v, labels[v]) for v in sorted(component))
        if not gas.roots.intersection(component) or len(piece) > gas.cutoff:
            state.add(piece)
    return frozenset(state)


def word_masses(gas):
    by_state = defaultdict(F)
    choices = [opts if v in gas.roots else (gas.baseline, *opts) for v, opts in enumerate(gas.options)]
    for labels in product(*choices):
        state = decompose(gas, labels)
        by_state[state] += gas.law.weight(*gas.law.packed(labels), "open")
    return by_state


def fixture(gas, first, rng):
    full = word_masses(gas)
    independent = {st: w for st, w in full.items() if all(p[0][0] >= first for p in st)}
    states, pieces = gas.catalog(first)
    assert set(states) == set(independent)
    checks = 0
    for state in states:
        assert gas.mass(state) == independent[state]
        row = gas.transition(state, pieces)
        assert min(row.values()) >= 0 and sum(row.values()) == 1
        for other, probability in row.items():
            if other != state:
                back = (F(1, 2*gas.law.n) if len(other) > len(state) else
                        gas.insertion(other, next(iter(state-other)))/(2*gas.law.n))
                assert probability*independent[state] == back*independent[other]
                checks += 1
        assert decompose(gas, gas.restore(state, rng)) == state
    return len(states), checks


def distance_order(law, start):
    dist = {start: 0}
    todo = deque([start])
    while todo:
        v = todo.popleft()
        for u in sorted(law.ports[v]):
            if u not in dist:
                dist[u] = dist[v]+1
                todo.append(u)
    return dist


def small_networks(rng):
    law = FourPhaseLaps(layout(96, 117))
    root = law.order[0]//3
    distances = distance_order(law, root)
    far = max(distances, key=distances.get)
    far_distances = distance_order(law, far)
    # Short, induced charts exercise covered and uncovered roots at finite separation.
    other = next(v for v, d in distances.items() if d == 2 and far_distances[v] >= 2)
    near = min(law.ports[other] & law.ports[root])
    extra = next(v for v, d in distances.items() if d >= 2 and far_distances[v] >= 2 and v != other)
    records = dict.fromkeys(range(law.n), 1)
    records[root], records[far] = 2, 3
    active = {root, far, near, other, extra, min(law.ports[far]-{other, near, extra})}
    options = {}
    for v in range(law.n):
        phase = records[v]
        flags = next(1 << j for j, pos in enumerate(law.positions[v]) if pos % law.n)
        options[v] = ({8*phase, 8*phase+flags} if v in (root, far) else
                      {8*phase+flags} if v in active else set())
    states = flows = 0
    for cutoff in (1, 2):
        assert separated(law.ports, {root, far}, 2*cutoff)
        gas = AnchoredComponents(law, 1, records, cutoff=cutoff, options=options)
        for first in (0, min(active)+1, max(active), law.n):
            size, comparisons = fixture(gas, first, rng)
            states += size
            flows += comparisons
        if cutoff == 2:
            blocking = ((other, next(iter(options[other]))),)
            assert gas.optional(blocking)
            assert 0 < gas.short_mass(root, gas.neighborhood(blocking)) < gas.short_mass(root, EMPTY)
    # The exact residual branch is selected explicitly on a true two-state marginal.
    tiny = {v: opts if v in (root, far, extra) else set() for v, opts in options.items()}
    gas = AnchoredComponents(law, 1, records, cutoff=1, options=tiny)
    states2, candidates = gas.catalog(0)
    assert len(states2) == 2 and len(candidates) == 1
    piece, = candidates
    v = piece[0][0]

    class Script:
        def __init__(self, draws):
            self.draws = iter(draws)

        def randrange(self, stop):
            answer = next(self.draws)
            assert 0 <= answer < stop
            return answer

    birth = Script([v, 1, *[1]*len(law.ports[v]), 0, 0, 0])
    assert gas.step(EMPTY, 0, birth) == states2[1]
    assert gas.step(states2[1], 0, Script([v, 0])) == EMPTY
    odds = gas.insertion(EMPTY, piece)
    equilibrium = odds/(1+odds)
    delta = F(1, 4)
    for steps in (0, 1, 2, 7):
        temporary = equilibrium*(1-(1-(1+odds)/(2*law.n))**steps)
        threshold = 1-(equilibrium-(1-delta)*temporary)/delta
        for offset, expected in ((-1, EMPTY), (0, states2[1])):
            class Boundary:
                def randrange(self, stop):
                    rank = stop*threshold
                    assert rank.denominator == 1
                    return rank.numerator+offset
            assert gas.residual_draw(0, steps, delta, Boundary()) == expected
    return states, flows


def native_checks(rng):
    law = FourPhaseLaps(layout(4, 73))
    canonical = drawings = rows = 0
    for a, b in product(range(4), repeat=2):
        if a == b:
            continue
        special = law.order[(a+b) % law.length]//3
        free = (special+1) % law.n
        pins = {v: b if v == special else a for v in range(law.n) if v != free}
        model = IsolatedRecordLaps(law, a, pins)
        gas = model.gas
        states, _ = gas.catalog(0)
        opened = phase_counts(law, "open", pins)
        printed = phase_counts(law, "printed", pins)
        assert sum(opened.values()) == 8*law.integer_scale*sum(map(gas.mass, states))
        assert printed[None] > 0
        joined = F(0)
        for state in states:
            _, blocked = gas.exterior(state)
            outside = F(1)
            base = [gas.baseline]*law.n
            for optional in state:
                outside *= gas.activity(optional)
                for v, label in optional:
                    base[v] = label
            for piece, w in gas.short_options(special, blocked):
                labels = base.copy()
                for v, label in piece:
                    labels[v] = label
                joined += outside*w*seam_average(law, labels)
                canonical += 1
        assert 8*law.integer_scale*joined == sum(printed.values())
        assert model.relative_partition(F(1, 8), rng=rng) == model.direct_partition() == 8*law.unit*joined
        pair = model.prepare_retained_sampler()(rng)
        rows += native_control(model, *pair, rng, score=False)
        drawings += 1
        full = model.prepare_sampler()(rng)
        assert set(full) == {abs(lit) for clause in law.literal.clauses for lit in clause}
        actual_b = sum((full[tr.packet.edge[0]] ^ full[tr.packet.edge[1]]) << i
                       for i, tr in enumerate(law.literal.transfers))
        assert model.matches(actual_b)
        rows += len(law.literal.clauses)
        drawings += 1
    # Exercise the common non-enumerating Markov branch at its certified cap and clock.
    model = IsolatedRecordLaps(law, 1, {0:1, 1:1, 2:2})
    labels = model.open_labels(rng)
    assert model.matches(law.packed(labels)[0]) and len(labels) == law.n
    law16 = FourPhaseLaps(layout(16, 73))
    special = law16.order[0]//3
    free = {(special+i) % law16.n for i in (1, 2, 3)}
    for a, b in ((0, 1), (1, 0), (1, 2)):
        pins = {v: b if v == special else a for v in range(law16.n) if v not in free}
        m = IsolatedRecordLaps(law16, a, pins)
        pair = m.prepare_retained_sampler()(rng)
        rows += native_control(m, *pair, rng, score=False)
        drawings += 1
        for site in (0, special):
            free = {(site+i) % law16.n for i in (1, 2)}
            before = dict.fromkeys(set(range(law16.n))-free-{site}, a)
            after = dict(before)
            after[site] = b
            ratio = (RecordEvidenceLaps(law16, after).direct_partition()
                     / RecordEvidenceLaps(law16, before).direct_partition())
            power = -255 if (a, b, site) == (1, 2, special) else -510
            assert F(2)**power <= ratio < F(2)**(power+1)
    return canonical, drawings, rows


if __name__ == "__main__":
    rng = Random(681211)
    rate_certificate()
    supports = percolation_codes()
    monomials = open_monomials()
    states, flows = small_networks(rng)
    canonical, drawings, rows = native_checks(rng)
    print(f"{monomials} isolated flag weights, {supports} rooted support codes, {states} induced states, {flows} reversible transitions")
    print(f"{canonical} seam-weighted canonical components, {drawings} full draws, {rows} printed rows")
