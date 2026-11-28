"""Select the two grouped port masks and the single-port queries between them."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappop, heappush
from itertools import permutations, product
import json
from math import isqrt
from pathlib import Path

from one_port_log_odds_sum import full_weight
from anchoring_one_copy_port_array import profile
from passive_clause_packet_controls import printed_rows
from two_block_raw_spin_search import private_ports


def ceil_ratio(a, b):
    return (a+b-1)//b


def port_window(rows, selectors, repetitions):
    if not rows or selectors <= 0 or repetitions <= 0:
        raise ValueError("Require positive compiler counts and a nonempty formula")
    incidence = defaultdict(list)
    truth = []
    for j,row in enumerate(rows):
        if len(row) != 3 or len({abs(x) for x in row}) != 3 or 0 in row:
            raise ValueError("Use proper three-literal rows on three distinct sites")
        truth.append(sum(x < 0 for x in row))
        for k,x in enumerate(row):
            incidence[abs(x)].append((j, x > 0, 3*j+k))
    deficit = ceil_ratio(10650*selectors, repetitions)
    failed = truth.count(0)
    if 8*failed < len(rows) or failed < deficit:
        raise ValueError("The printed zero gauge must meet the initial cold certificate")

    def gain(site):
        repaired = sum(positive and truth[j] == 0 for j,positive,_ in incidence[site])
        broken = sum(not positive and truth[j] == 1 for j,positive,_ in incidence[site])
        return len(incidence[site])+repaired-broken

    current = {site:gain(site) for site in incidence}
    heap = []

    def push(site):
        heappush(heap, (-F(current[site],len(incidence[site])),site,current[site]))

    for site in current:
        push(site)
    order, weight = [], 0
    cold_weight, cold_loss = 0, failed
    while weight < failed:
        while True:
            negative_ratio,site,recorded = heappop(heap)
            if current.get(site) == recorded:
                break
        assert -negative_ratio >= F(36,47)
        del current[site]
        degree = len(incidence[site])
        weight += degree
        failed += degree-recorded
        neighbors = set()
        for j,positive,port in incidence[site]:
            truth[j] += 1 if positive else -1
            order.append(port)
            neighbors.update(abs(x) for x in rows[j] if abs(x) in current)
        for other in neighbors:
            current[other] = gain(other)
            push(other)
        if weight-failed <= -deficit:
            cold_weight, cold_loss = weight,failed
    cold, hot = [0]*(3*len(rows)), [0]*(3*len(rows))
    for pos,port in enumerate(order):
        hot[port] = 1
        cold[port] = int(pos < cold_weight)
    flips = [v+1 for v in order[cold_weight:]]
    d = max(map(len,incidence.values()))
    assert cold_weight-cold_loss <= -deficit
    assert 0 <= weight-failed < 2*d
    assert 2*len(flips) >= deficit+weight-failed
    assert len(flips) <= 2*d+F(47,36)*deficit
    return {"cold_ports":cold,"hot_ports":hot,"flips":flips,
            "cold_loss":cold_loss,"hot_loss":failed,"deficit":deficit}


def query(result, step):
    flips = result["flips"]
    if not 1 <= step <= len(flips):
        raise ValueError("Step must index a flip, starting at one")
    pins = result["cold_ports"].copy()
    for port in flips[:step-1]:
        pins[port-1] = 1
    port = flips[step-1]
    pins[port-1] = None
    return {"first_copy_ports":pins,"free_port":port}


def selector_count(rows):
    n = len({abs(x) for row in rows for x in row})
    slots = 2*(n+3*len(rows))+2*7*len(rows)
    return (isqrt(slots-1)+1)**2


def check_masks(rows, result):
    owners = [abs(x) for row in rows for x in row]
    degree = defaultdict(int)
    for site in owners:
        degree[site] += 1
    maximum = max(degree.values())
    for key,loss in (("cold_ports","cold_loss"),("hot_ports","hot_loss")):
        pins = result[key]
        seen = {}
        for j,row in enumerate(rows):
            for k,x in enumerate(row):
                bit = pins[3*j+k]
                assert seen.setdefault(abs(x),bit) == bit
        assert result[loss] == sum(not any(bool(seen[abs(x)]) == (x > 0) for x in row)
                                   for row in rows)
    pins = result["cold_ports"].copy()
    for step,port in enumerate(result["flips"],1):
        assert pins[port-1] == 0
        pins[port-1] = None
        assert pins == query(result,step)["first_copy_ports"]
        pins[port-1] = 1
        assert sum(pins)-profile(rows,owners,pins) <= 3*maximum
    assert pins == result["hot_ports"]


def average_controls():
    shape = [(1,2,3),(1,3,4),(2,3,4),(1,2,4)]
    states = moves = 0
    for mask in range(1 << 12):
        rows = [tuple(x*(-1 if mask >> (3*j+k) & 1 else 1) for k,x in enumerate(row))
                for j,row in enumerate(shape)]
        def loss(word):
            return sum(not any(bool(word >> (abs(x)-1) & 1) == (x > 0) for x in row)
                       for row in rows)
        if 8*loss(0) < len(rows):
            continue
        for word in range(16):
            states += 1
            v, w = loss(word), 3*word.bit_count()
            if w >= v:
                continue
            gains = [3+v-loss(word | (1<<i)) for i in range(4) if not word >> i & 1]
            assert 47*sum(gains) >= 36*3*len(gains)
            moves += len(gains)
    return states,moves


def connected_controls():
    a = 39_000_000
    reports = []
    for count in (32,1024):
        for sat in (False,True):
            rows = []
            for j in range(count):
                for signs in product((1,-1),repeat=3):
                    if sat and signs == (-1,-1,-1):
                        continue
                    rows.append(tuple(sign*(2*j+k+1) for k,sign in enumerate(signs)))
            n = selector_count(rows)
            window = port_window(rows,n,a)
            check_masks(rows,window)
            reports.append((sat,count,n,window["deficit"],len(window["flips"])))
    return reports


def physical_control():
    rows = [(1,2,3)]
    window = port_window(rows,selector_count(rows),39_000_000)
    assert len(window["flips"]) == 1 and window["flips"][0] == 1
    one,_ = private_ports(rows,3)
    clauses = one+[tuple(x+6 if x > 0 else x-6 for x in row) for row in one]
    # Use a small native ring with one repetition to check the identity by
    # two independent transfer directions. The promise bounds use the strong
    # original parameters analytically.
    endpoints,bit_mass = [0,0],[0,0]
    mask = query(window,1)["first_copy_ports"]
    for centers in product(range(2),repeat=3):
        for second in product(range(2),repeat=6):
            for z,endpoint in enumerate((window["cold_ports"],window["hot_ports"])):
                endpoints[z] += full_weight(centers+tuple(endpoint)+second,clauses,True)
                free = tuple(z if p is None else p for p in mask)
                bit_mass[z] += full_weight(centers+free+second,clauses,False)
    p = F(bit_mass[1],sum(bit_mass))
    assert p/(1-p) == F(endpoints[1],endpoints[0]) and endpoints[0] != endpoints[1]
    return 2*2**9


def local_gate_controls():
    lam = F(1,256)

    @lru_cache(None)
    def gate(phase, literals):
        return sum(lam**printed_rows(phase,g,literals).count(0) for g in (0,1))

    padded = sorted(set(permutations((0,0,1))) | set(permutations((0,1,1))))
    cases = 0
    for pos in range(3):
        for initial in product((0,1),repeat=3):
            for center in (0,1):
                for first,second in product(padded,repeat=2):
                    for phase in (0,1):
                        masses = []
                        for x in (0,1):
                            old = tuple(v ^ int(i == pos and x == 1) for i,v in enumerate(initial))
                            u,v = (1-x,center),(x,1-center)
                            inputs = [old,tuple(u[k] for k in first),tuple(v[k] for k in second)]
                            assert sum(not any(q) for q in inputs) <= 2
                            value = lam**(x*(1-phase))
                            for q in inputs:
                                value *= gate(phase,q)
                            masses.append(value)
                        odds = masses[1]/masses[0]
                        # Restore the bridges and the majority selectors.
                        factor = F(16,7)
                        bounds = (lam/3,3*lam) if phase == 0 else (lam**2,lam**-2)
                        assert bounds[0] <= odds/factor and factor*odds <= bounds[1]
                        cases += 1
    assert F(47,6)*F(1775,1774)+F(1,8) < 8
    assert (F(15,128)-F(1,16))/(3-F(1,16)) == F(7,376) > F(1,54)
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance",type=Path,help="JSON with rows, selectors and repetitions")
    parser.add_argument("--step",type=int,help="Return only this one-based query mask")
    args = parser.parse_args()
    if args.instance:
        data = json.loads(args.instance.read_text())
        result = port_window(data["rows"],data["selectors"],data["repetitions"])
        print(json.dumps(query(result,args.step) if args.step is not None else result))
        return
    assert 2560**1774 < 2*2559**1774 and 2560**1775 > 2*2559**1775
    assert 16*2560 < 121*341
    assert F(41,10)**16 < 2**33
    print("Coherent assignments and available moves checked:",average_controls())
    print("YES flag, blocks, selectors, threshold, individual flips:",connected_controls())
    print("Isolated phase comparisons with bridge and minority bounds:",local_gate_controls())
    print("Raw assignments in the two-way full ring check:",physical_control())


if __name__ == "__main__":
    main()
