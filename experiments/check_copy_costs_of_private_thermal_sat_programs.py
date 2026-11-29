"""Check stopped-copy coupling, coherent filters and real near-square path restrictions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, sqrt
from random import Random

import networkx as nx

from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from normalized_sat_rows_from_private_quantum_messages import draw_with_known_sector_masses
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs
from transporting_one_pinned_sector_of_the_retained_sat_law import image


def posterior(x, ratio):
    return ratio*x/(1+(ratio-1)*x)


def filter_checks():
    atoms = bounds = differences = 0
    for ratio in (F(1), F(7,5), F(3), F(17), F(256)):
        for x in (F(0), F(1,1+ratio), F(1,3), F(7,8), F(1)):
            accept = x + (1-x)/ratio
            assert x/accept == posterior(x,ratio)
            assert 1/accept <= ratio
            for steps in range(1,7):
                # Law of the classical mixture of all orthogonal copy strings.
                marks = sum(x**sum(s)*(1-x)**(steps-sum(s))
                            for s in product((0,1),repeat=steps) if any(s))
                assert marks == 1-(1-x)**steps <= steps*x
                # A strict cap can implement a truncated geometric series.
                total = sum((1-accept)**j*x for j in range(steps))
                assert total == posterior(x,ratio)*(1-(1-accept)**steps)
                atoms += 2**steps
                bounds += 1
        for n in range(1,8):
            diff = sum((-1)**(n-j)*comb(n,j)*posterior(F(j,n),ratio) for j in range(n+1))
            # The nth forward difference of a nonconstant fractional-linear
            # function is nonzero at every order unless the denominator is flat.
            assert (diff != 0) == (ratio != 1 or n == 1)
            differences += 1
        assert posterior(1/(1+ratio), ratio) == F(1,2)

    class QueuedCoins:
        def __init__(self, values):
            self.coins = iter(values)
        def randrange(self, modulus):
            value = next(self.coins)
            assert 0 <= value < modulus
            return value

    for n in range(7):
        outcomes = iter([0]*n+[1])
        coins = QueuedCoins([2]*n+[0])
        assert draw_with_known_sector_masses([F(1,7), F(3,7)], lambda _: next(outcomes), coins) == (1,n+1)
        assert draw_with_known_sector_masses([1,1], lambda _: 0, QueuedCoins([0])) == (0,1)
    return atoms, bounds, differences


def coherent_checks():
    tests = 0
    for ratio in (1,2,3,5,9,16,64,256,1024):
        attempts = ceil(2*sqrt(ratio))
        for numerator in range(33):
            x = F(numerator,32)
            success = x + (1-x)/ratio
            # Amplitude multipliers on the success and failure directions.
            # Applying each reflection directly keeps the arithmetic rational.
            good = bad = F(1)
            ps = []
            for _ in range(attempts):
                p = success*good**2
                assert p+(1-success)*bad**2 == 1
                if p:
                    assert good**2*x/p == posterior(x,ratio)
                ps.append(p)
                # Flip success, then reflect about the initial state.
                dot = -success*good+(1-success)*bad
                good, bad = 2*dot+good, 2*dot-bad
                tests += 1
            assert (success + sum(ps)/attempts)/2 >= F(1,8)
    return tests


def native_path(decorated):
    rng = Random(1911+decorated)
    length = 5
    edges = [(j,j+1) for j in range(length)]
    old = printed_bundle_rows(edges, 80, dict.fromkeys(edges,40))
    blocks = print_native(old,decorated)[2]
    printed, _ = transformed([row for block in blocks for row in block], rng)
    del blocks
    reader = NativePlanePairs(printed)
    by_edge = defaultdict(list)
    for i,edge in enumerate(reader.edges):
        if (reader.target >> i) & 1 == 0:
            by_edge[edge].append(i)
    scopes = sorted(by_edge)
    assert len(scopes) == length and all(len(v)==40 for v in by_edge.values())
    assert nx.is_tree(nx.Graph(scopes))
    sites = {v:j for j,v in enumerate(reader.checks.sites)}
    retained = (26*len(sites)+24)//25
    sector_masks, degrees, counts = [], Counter(), []
    for j,scope in enumerate(scopes):
        count = retained//length + (j < retained%length)
        masks = []
        for i in by_edge[scope][:count]:
            slots = [abs(v) for v in reader.checks.slots[reader.checks.pivots[i]]]
            degrees.update(slots)
            mask = sum(1 << sites[v] for v in slots)
            assert mask.bit_count() == 60
            masks.append(mask)
        assert len(set(masks)) == 1 and len(masks) == count
        counts.append(count)
        sector_masks.append(masks[0])
    assert max(degrees.values()) <= 128
    assert sum(counts) == retained and image(sector_masks,0)==0
    # One true named representative per bundle-parity word. Each has the
    # same number of preimages since different bundles are disjoint.
    bits = tuple(sites[v[0]] for v in reader.bundles)
    outcomes = [image(sector_masks,sum(((w>>j)&1)<<v for j,v in enumerate(bits)))
                for w in range(1<<len(bits))]
    assert Counter(outcomes) == dict.fromkeys(range(1<<length),2)
    return len(printed), reader, scopes, sector_masks, counts, outcomes, max(degrees.values())


def native_ratio(decorated):
    print_count, reader, _, sector_masks, counts, outcomes, degree = native_path(decorated)
    length = len(sector_masks)
    retained = sum(counts)
    all_flipped = (1<<length)-1
    checks = 0
    for w in (F(1),F(7,8),F(1,256)):
        penalties = [w**sum(c for j,c in enumerate(counts) if (v>>j)&1) for v in range(1<<length)]
        ratio = w**(-retained)
        for shift in range(1<<length):
            masses = [F(0)]*(1<<length)
            for v in outcomes:
                masses[v] += penalties[v^shift]
            assert masses[shift]/masses[shift^all_flipped] == ratio
            x = 1/(1+ratio)
            assert x*masses[shift] == (1-x)*masses[shift^all_flipped]
            checks += len(outcomes)
    return print_count, len(reader.checks.sites), retained, degree, 8*retained, checks


if __name__ == "__main__":
    print("Orthogonal strings, finite copy bounds and forward differences", filter_checks(), flush=True)
    print("Rational coherent reflection steps", coherent_checks(), flush=True)
    for decorated in (False,True):
        print("Printed rows, named sites, retained rows, max degree, log2 mass ratio, translated words",
              native_ratio(decorated), flush=True)
