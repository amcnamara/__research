"""Replay the coherent YES starts, stationary separator and named-bit hitting comparisons."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_weight
from check_affine_xor_path_evidence import direct_loss
from check_fractional_matching_orientations import literal_masses, physical_fixture
from check_physical_parity_block_connectors import decoded
from cold_switch_parity_walk import PhysicalParityScan, SignedRound, corner_witnesses, decoding_exponent, shell_exponent
from soft_matching_expander_first_edge import breaks
from two_positive_rounds_on_expander_copies import pack, table_failures, unpack
from xor_output_parity_path import ParityStage


def printed(rng):
    assignments = cut_checks = local_checks = 0
    sizes = []
    for r in (1, 2, 4, 7):
        old, enc, switch, clouds, wrong, correct = corner_witnesses(r)
        assert len(old) == 32*r and len(enc.clauses) == 65*r and enc.length == 22230*r
        old_zero = {abs(lit): 0 for row in old for lit in row}
        assert direct_loss(old, old_zero) == 0
        cloud = clouds[switch]
        h = len(cloud.sites)
        d = 35*r
        side = 1+isqrt(d-1)
        assert h == 24*side*side+3*d+2*(d % 2) >= 945*r
        assert shell_exponent(enc.length, sum(wrong), h) <= -21000*r
        assert shell_exponent(enc.length, sum(wrong), h, 8*r) <= -3900*r
        assert sum(wrong) == 10944*r and sum(correct) == 10920*r
        assert (wrong[0], correct[0]) == (1, 0) and cloud.sites[cloud.terminal] == 0
        first = SignedRound(enc.length, enc.tables)
        for initial, switch_value in ((wrong, 0), (correct, 1)):
            phases, flags, padding = unpack(enc, clouds, initial)
            assert list(phases[switch]) == [switch_value]*h and not any(flags)
            assert padding == bytes((0, 0, 1, 1))*(len(padding)//4)
            assert not (table_failures(enc, initial) or breaks(initial))
            assert pack(enc, clouds, phases, flags, padding) == initial
            assert first.local_costs(initial, 0)[switch_value] == 2
            assignments += 1
        phases, flags, padding = unpack(enc, clouds, wrong)
        for ones in (0, 1, 8*r, h//2-8*r, h//2, h//2+1):
            sample = set(rng.sample(range(h), ones))
            phases[switch] = [int(j in sample) for j in range(h)]
            word = pack(enc, clouds, phases, flags, padding)
            cost = table_failures(enc, word)+breaks(word)
            assert 2*cost == cloud.cost_twice(phases[switch])
            assert 1563*cost >= min(ones,h-ones)
            assert word[0] == 1-phases[switch][cloud.terminal]
            cut_checks += 1
            for site in [0, enc.padding-1, enc.length-1, rng.randrange(enc.length)]:
                costs = first.local_costs(word, site)
                previous = word[site]
                word[site] ^= 1
                assert table_failures(enc, word)+breaks(word)-cost == costs[1-previous]-costs[previous]
                word[site] = previous
                local_checks += 1
        sizes.append((r, h, enc.length))
    return sizes, assignments, cut_checks, local_checks


def ray_bounds():
    assert 2560**1000 < 2*2559**1000
    a = 200000
    exponent = decoding_exponent(a)
    for r in range(1, 1025):
        assert shell_exponent(22230*r, 10944*r, 945*r) <= -21000*r
        assert shell_exponent(22230*r, 10944*r, 945*r, 8*r) <= -3900*r
    return 2048, exponent


def exact_small_walk():
    # Two alternating equality matchings on a six-cycle, with independent physical odds q.
    k, q, eta = 6, F(1, 2), F(1, 256)
    space = range(1 << k)
    weights = [q**x.bit_count()*eta**sum((x >> i ^ x >> ((i+1) % k)) & 1 for i in range(k)) for x in space]
    initial = (1 << k)-1
    root_floor = 1/(1+eta**-2/q)
    shell = {x for x in space if x.bit_count() == k//2}
    separator = sum(weights[x] for x in shell)/weights[initial]
    denom = 1
    exact = []
    for x in space:
        row = Counter()
        for i in range(k):
            z = x ^ (1 << i)
            move = weights[z]/(k*(weights[z]+weights[x]))
            row[z] += move
            row[x] += F(1, k)-move
            assert root_floor <= k*move <= 1-root_floor
        assert sum(row.values()) == 1
        denom = lcm(denom, *(p.denominator for p in row.values()))
        exact.append(row)
    integer = [{y: int(p*denom) for y,p in row.items()} for row in exact]
    for x in space:
        assert all(weights[x]*p == weights[y]*exact[y][x] for y,p in exact[x].items())
    current = [0]*len(space)
    current[initial] = 1
    no_majority = current.copy()
    no_read = current.copy()
    normal = 1
    checks = 0
    for t in range(1, 33):
        def advance(values, retain):
            out = [0]*len(space)
            for x, weight in enumerate(values):
                for y, transition in integer[x].items():
                    if retain(y):
                        out[y] += weight*transition
            return out
        current = advance(current, lambda x: True)
        no_majority = advance(no_majority, lambda x: x.bit_count() >= k//2)
        no_read = advance(no_read, lambda x: x & 1)
        normal *= denom
        assert sum(current) == normal
        hit_majority = 1-F(sum(no_majority),normal)
        hit_root = 1-F(sum(no_read),normal)
        at_root = F(sum(current[::2]), normal)
        refreshed = 1-F(k-1,k)**t
        assert hit_majority <= (t+1)*separator
        assert 1-(1-root_floor/k)**t <= hit_root
        assert root_floor*refreshed <= at_root <= (1-root_floor)*refreshed
        checks += 1
    return sum(map(len, exact)), checks, float(hit_majority), float(hit_root)


def native(rng):
    body, rows = physical_fixture()
    masses = literal_masses(body, rows)
    edges = [(i, i+1) for i in range(4)]
    tables = [((0, 3, 2), (0, 7)), ((1,), (0, 1))]
    comparisons = intervals = steps = completions = 0
    fixed = ParityStage(body.stage, {}, 2)
    for eta in (F(1, 2**64), F(1, 2**43)):
        walk = PhysicalParityScan(body, edges, tables, eta, copies=2)
        words = [bytearray((x >> i) & 1 for i in range(4)) for x in range(16)]
        weights = [mass*eta**(breaks(w)+sum(sum(w[i] << j for j,i in enumerate(sites)) not in ok
                                            for sites,ok in tables)) for mass,w in zip(masses, words)]
        for i in range(4):
            for x, word in enumerate(words):
                if x >> i & 1:
                    continue
                y = x ^ (1 << i)
                st = walk.site_stage(word, i)
                l, h = st.weights[(0,)]*masses[x], st.weights[(1,)]*masses[y]
                assert h*weights[x] == l*weights[y]
                assert weights[x]*h/(l+h) == weights[y]*l/(l+h)
                comparisons += 2
                if x == 0:
                    lo, hi = local_interval(st, F(1, 8))
                    assert lo <= l+h <= hi <= F(9, 8)*lo
                    intervals += 1
        word = bytearray([1]*4)
        for _ in range(3):
            previous = word.copy()
            i = walk.step(word, rng)
            assert all(x == y for j,(x,y) in enumerate(zip(previous, word)) if j != i)
            steps += 1
        bits, colors = walk.complete(word, rng)
        x, p, output = decoded(body, fixed, bits, colors)
        assert x == sum(bit << j for j,bit in enumerate(word))
        assert fixed.atom_weight(p, output) == literal_weight(rows, fixed.base, bits, colors) > 0
        completions += 1
    return len(masses), comparisons, intervals, steps, completions


if __name__ == "__main__":
    rng = Random(98693)
    print("Printed sizes (r, switch halves, all parities), coherent words, cuts and edit tests:", printed(rng), flush=True)
    print("Integer shell bounds and dyadic penalty exponent at a=200000:", ray_bounds(), flush=True)
    print("Finite transitions, horizons, majority and raw-bit hits:", exact_small_walk(), flush=True)
    print("Native masses, conditional flows, enclosures, raw updates and full completions:", native(rng), flush=True)
