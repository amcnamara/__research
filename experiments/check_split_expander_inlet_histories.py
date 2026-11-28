"""Check inlet clocks on printed rows and reproduce canonical unit-rate trajectories."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random
from sys import argv

from active_core_sets_on_the_split_expander import EXPECTED
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from two_incoming_sources_on_the_split_expander import (
    PulseCertificate, cross_minimum, paired_minimum, renewal_floor, snapshot_profiles,
)
from walking_after_mandatory_occurrence_splitting import SplitRows


def topology(k, seed):
    model = SplitRows(frontend(k, oriented_graph(k, Random(seed))))
    position = {v: (p, j) for p, fiber in model.fibers.items() for j, v in enumerate(fiber)}
    inbound = defaultdict(list)
    seen = set()
    donors = set()
    for i in range(8*k, 16*k):
        tail, u, v = model.effective[i]
        p, j = position[-tail]
        a, x = position[u]
        b, y = position[v]
        source, target = (p-1)//2, (a-1)//2
        assert a % 2 and b == a+1 and x == y
        assert (source < k) != (target < k)
        if source < k:
            assert j in (1, 2) and x == 2*(j-1)+(p-1)%2
            clocks = {("cycle", p, j, "delete"), ("work", i, 0), ("work", i, 1), ("work", i, 2)}
            if j == 1:
                clocks.update({("cycle", p, 0, "add"), ("cycle", p, 0, "delete"), ("pin", p, 0)})
            assert seen.isdisjoint(clocks)
            seen.update(clocks)
            initial = model.fibers[p][0 if j == 1 else 2]
            assert initial not in donors
            donors.add(initial)
        else:
            assert j in (4, 5) and x == 3+2*(j-4)+(p-1)%2
            for q in (a, b):
                assert ("cycle", q, x, "delete") not in seen
        inbound[target].append(-tail-1)
    assert all(len(vs) == 4 for vs in inbound.values()) and len(inbound) == 2*k
    assert len({v for vs in inbound.values() for v in vs}) == 8*k
    return model, inbound, len(seen)


def local_checks():
    marks = 0
    for target, tail in product(range(256), range(16)):
        m = tail.bit_count()
        births = 0
        for j in range(4):
            if tail >> j & 1 and not target & (3 << (2*j)):
                for pos in (2*j, 2*j+1):
                    births += bool(target | (1 << pos))-bool(target)
        assert births == (2*m if not target else 0)
        deaths = sum(bool(target)-bool(target & ~(1 << j)) for j in range(8) if target >> j & 1)
        assert deaths <= int(bool(target))
        marks += 1
    rng = Random(590128)
    for _ in range(128):
        data = [(rng.randrange(1, 100), rng.randrange(1, 80), rng.randrange(1, 73)) for _ in range(16)]
        brute = sum(p*q*min(g*b, h*a) for p, g, a in data for q, h, b in data)
        assert brute == paired_minimum(data)
        left, right = data[:7], data[7:]
        assert cross_minimum(left, right) == sum(p*q*min(g*b, h*a) for p, g, a in left for q, h, b in right)
    for j, bound in enumerate((247, 374, 416, 437), 1):
        lam = F(2*j+1, 3)
        # Positive Taylor terms lower-bound exp(6 lambda).
        term = total = F(1)
        for degree in range(1, 25):
            term *= 6*lam/degree
            total += term
        assert 1-F(5001, 10000)*lam/(F(2*j, 3)*(1-1/total)) > F(bound, 1000)
    return marks, 128


def renewal_checks():
    k = 4
    model, _, _ = topology(k, 87)
    bits = [0]*model.clones
    for p, fiber in model.fibers.items():
        role = 0 if p <= 2*k else 1 if p <= 4*k else 2+(p-4*k-1)%3
        for j, v in enumerate(fiber):
            bits[v-1] = int(EXPECTED[role][j])
    profiles = snapshot_profiles(model, bits, k)
    assert profiles == {((50, 50), ("birth", "birth", "live", "live")): k}
    cert = PulseCertificate(2, 1, 8)
    base, gains = cert.score()
    assert renewal_floor(cert, profiles) == k*(base+sum(gains))
    empty = snapshot_profiles(model, [0]*model.clones, k)
    assert renewal_floor(cert, empty) == 0
    base, gains = cert.score((3, 50), ("off", "live", "off", "live"))
    assert base > 0 and gains[0] == gains[2] == 0 and gains[1]+gains[3] > 0
    return len(profiles), len(empty), len(gains)


def simulate(k, deadline, seed, verify=False):
    model, inbound, _ = topology(k, seed)
    # Consume graph generation from the same seeded stream as the original probe.
    rng = Random(seed)
    oriented_graph(k, rng)
    bits = [0]*model.clones
    for p, fiber in model.fibers.items():
        role = 0 if p <= 2*k else 1 if p <= 4*k else 2+(p-4*k-1)%3
        for j, v in enumerate(fiber):
            bits[v-1] = int(EXPECTED[role][j])
    rows = model.effective
    incidence = [[] for _ in bits]
    counts, failed, slots = [], [], {}
    for i, row in enumerate(rows):
        count = sum(bits[abs(v)-1] ^ (v < 0) for v in row)
        counts.append(count)
        if not count:
            slots[i] = len(failed)
            failed.append(i)
        for lit in row:
            incidence[abs(lit)-1].append((i, 1 if lit > 0 else -1))
    steps, clock, minimum = 0, 0., len(failed)
    while failed and clock < deadline:
        clock += rng.expovariate(len(failed))
        if clock > deadline:
            break
        row = rows[rng.choice(failed)]
        choice = rng.randrange(3)
        steps += 1
        if choice < len(row):
            v = abs(row[choice])-1
            change = 1-2*bits[v]
            bits[v] ^= 1
            for i, sign in incidence[v]:
                old = counts[i]
                counts[i] += sign*change
                if not counts[i]:
                    slots[i] = len(failed)
                    failed.append(i)
                elif not old:
                    index = slots.pop(i)
                    last = failed.pop()
                    if index < len(failed):
                        failed[index] = last
                        slots[last] = index
        minimum = min(minimum, len(failed))
        if verify:
            literal, _ = model.projected(bits)
            assert len(failed) == literal
            for shore in (0, k):
                covered = sum(any(bits[x] for x in inbound[v]) for v in range(shore, shore+k))
                assert covered <= literal
        if 2*len(failed) < k:
            break
    histogram = Counter(sum(bits[x] for x in inbound[v]) for v in range(k, 2*k))
    return steps, minimum, tuple(histogram[i] for i in range(5))


if __name__ == "__main__":
    print("Joint tail/head words and independent minimum sums", local_checks())
    print("Disjoint incoming donor clocks", topology(32, 591)[2])
    print("Canonical, empty and heterogeneous renewal controls", renewal_checks())
    print("Small native transitions", simulate(4, 19, 781, verify=True))
    if "--simulate" in argv:
        for k, deadline in ((64, 4096), (128, 2048)):
            for seed in (13, 14, 15):
                print("Canonical k, time, seed, steps, minimum, Q input histogram",
                      k, deadline, seed, simulate(k, deadline, seed), flush=True)
