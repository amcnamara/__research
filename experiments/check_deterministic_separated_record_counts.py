"""Check the independent-root representation, connected coefficients and native seam."""

from fractions import Fraction as F
from itertools import product
from math import prod

from check_isolated_record_exceptions_on_dense_laps import (
    FourPhaseLaps, distance_order, layout, word_masses,
)
from counting_separated_conflicting_records import OpenRecordSeries, partition_from_log, restored_interval
from dense_lap_partition_count import endpoint_names, seam_average
from fields_at_a_given_spacer_order import normalize_log
from isolated_record_exceptions_on_dense_laps import AnchoredComponents, EMPTY, IsolatedRecordLaps
from truncating_physical_cycle_scores import subsets


def small_zero_free_budget():
    short = sum(36**(s-1) * 31**s * F(101, 100)**s
                * min(F(1, 2**256), F(1, 2**(13*s))) for s in range(1, 101))
    x = F(3125*31*101, 256*448*100)
    unmarked = short + F(5, 16) * x**101 / (1-x)
    assert 0 < unmarked < F(1, 4_000_000)
    assert F(1001, 1000)**1024 > 2
    # exp(theta) <= 1/(1-theta) for 0 <= theta < 1.
    relative = F(1001, 1000) / (1-(7+4*1401)*unmarked)
    assert relative < F(1004, 1000)
    assert relative / (1 - F(1004, 1000) / 448) < F(101, 100)
    return 100


def check_latent(gas):
    """Sum background choices directly, including a forced singleton at a covered root."""
    roots = tuple(sorted(gas.roots))
    tables = [gas.short_table(v) for v in roots]
    exact = word_masses(gas)
    atoms = 0
    for state, expected in exact.items():
        absorbed, blocked = gas.exterior(state)
        prefactor = prod((gas.activity(p) for p in state), start=F(1))
        for root in absorbed:
            single = ((root, 8*(gas.options[root][0]//8)),)
            prefactor /= gas.activity(single)
        total = F(0)
        for decorated in product(*tables):
            atoms += 1
            for root, (piece, weight) in zip(roots, decorated):
                if root in absorbed:
                    if piece != ((root, 8*(gas.options[root][0]//8)),):
                        break
                elif blocked & gas.support(piece):
                    break
            else:
                total += prefactor * prod(w for p, w in decorated)
        assert total == expected
    return atoms


def polynomial_and_seams():
    law = FourPhaseLaps(layout(96, 117))
    first = law.order[0] // 3
    dist = distance_order(law, first)
    second = max(dist, key=dist.get)
    far = distance_order(law, second)
    middle = next(v for v in dist if dist[v] == 2 and far[v] > 1)
    near = min(law.ports[middle] & law.ports[first])
    # Include a disconnected physical piece and the two interacting root neighborhoods.
    sites = {first, second, near, middle, min(law.ports[second])}
    records = dict.fromkeys(range(law.n), 1)
    records[first], records[second] = 2, 3
    options = {}
    for v in range(law.n):
        flag = next(1 << j for j, i in enumerate(law.positions[v]) if i % law.n)
        record = 8 * records[v]
        options[v] = ((record, record+flag) if v in (first, second)
                      else (record+flag,) if v in sites else ())
    derived = ghost = filtered = 0
    for cap in (1, 2):
        gas = AnchoredComponents(law, 1, records, cutoff=cap, options=options)
        ghost += check_latent(gas)
        engine = OpenRecordSeries(gas)
        exact = word_masses(gas)
        poly = [F(0)]*(len(sites)+1)
        for state, mass in exact.items():
            poly[sum(len(p) for p in state)] += mass
        assert engine.interval(F(1, 100)) == (sum(poly), sum(poly))
        reads = 2*len(sites)+3
        expected = normalize_log(poly + [F(0)]*(reads+1-len(poly)))
        assert list(engine.coefficients(reads)) == expected
        for support in subsets(sites):
            wanted = sum(m for st,m in exact.items() if frozenset(v for p in st for v,_ in p)==support)
            assert engine.coefficient_of_support(support)*engine.background == wanted
            derived += 1
        # Price the joins with restricted-domain partition differences and compare with explicit labels.
        names = endpoint_names(law)
        visible = tuple(v for v in names if v in gas.host)
        def join(labels):
            return seam_average(law, {v:labels.get(v, gas.baseline) for v in names})
        initial = [gas.baseline]*law.n
        pay = F(0)
        for choices in product(*(options[v] if v in gas.roots else (gas.baseline,*options[v])
                                 for v in sorted(sites))):
            labels = initial.copy()
            for v,a in zip(sorted(sites), choices):
                labels[v]=a
            pay += law.weight(*law.packed(labels), "open") * seam_average(law, labels)
        actual = restored_interval(gas, records, visible, join, F(1, 5))
        assert actual == (pay,pay)
        # Outward interval errors may add on both signs in the endpoint expansion.
        def noisy(child, err):
            nonlocal filtered
            lo,hi = OpenRecordSeries(child).interval(err)
            filtered += 1
            return lo/(1+err/3), hi*(1+err/3)
        lo,hi = restored_interval(gas, records, visible, join, F(1,5), noisy)
        assert 0 < lo <= pay <= hi <= F(6,5)*lo
    # Exercise the certified cutoff and the log-to-mass truncation on a separate one-root input.
    records[second] = 1
    options[second] = ()
    gas = AnchoredComponents(law, 1, records, options=options)
    poly = [F(0)]*(len(sites)+1)
    for state, mass in word_masses(gas).items():
        poly[sum(map(len, state))] += mass
    assert sum(abs(c)*8**i for i,c in enumerate(poly) if i) < poly[0]
    expected = normalize_log(poly+[F(0)]*len(sites))
    assert tuple(expected) == OpenRecordSeries(gas).coefficients(len(expected)-1)
    for order in range(1,len(expected)):
        tail = F(len(sites), 7*8**order)
        eps = min(F(1), 32*tail)
        a,b = partition_from_log(poly[0], sum(expected[:order+1]), tail, eps)
        assert a <= sum(poly) <= b <= (1+eps)*a
    return derived, ghost, filtered


def full_counts():
    count = 0
    for n in (4,8,12):
        law = FourPhaseLaps(layout(n, 117))
        for phase in range(4):
            rare = law.order[0]//3
            free = (rare+1) % n
            pins = dict.fromkeys(set(range(n))-{free},phase)
            pins[rare] = (phase+1)%4
            model = IsolatedRecordLaps(law,phase,pins)
            expected = model.direct_partition()
            assert model.partition_interval(F(1,1000)) == (expected,expected)
            count += 1
    return count


if __name__ == "__main__":
    print("activity sizes and zero-free margins", small_zero_free_budget(), flush=True)
    print("support coefficients, independent-root states, signed endpoint filters", polynomial_and_seams(), flush=True)
    print("full printed deterministic intervals", full_counts())
