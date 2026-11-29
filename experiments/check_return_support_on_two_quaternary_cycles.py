"""Check cycle returns, external conditioning and a literal mixed-connection layout."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from check_irregular_quaternary_quotients import cubic_expansion
from check_root_support_on_mixed_quaternary_additions import permutation_matrix
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from protected_cores_in_mixed_quaternary_additions import core_size, is_crossed_mixture
from recovering_quaternary_addition_from_signed_packets import signed_packet
from return_support_on_two_quaternary_cycles import CROSSED, TwoCycleRootLaw, certify_pair, crossed_weight
from root_support_on_mixed_quaternary_additions import DIGITS, quotient, suppress_regions
from sampling_closed_quaternary_additions import port_sign


def cycle_controls():
    frames = tuple(permutations(DIGITS))
    rng = Random(23898)
    choices = list(product(frames, repeat=2))
    choices += [rng.choices(frames, k=k) for k in (3, 4, 5) for _ in range(24)]
    shifts_checked = 0
    for fs in choices:
        successes = trials = 0
        for shifts in product(DIGITS, repeat=len(fs)-1):
            u = list(DIGITS)
            for f, t in zip(fs[:-1], shifts):
                u = [(-f[x]-t) % 4 for x in u]
            frame = tuple(fs[-1][x] for x in u)
            masses = Counter((x+y) % 4 for x, y in enumerate(frame))
            assert (frame in CROSSED) == (len(masses) == 3)
            successes += frame in CROSSED
            trials += 1
        crossed = sum(f in CROSSED for f in fs)
        assert F(successes, trials) == F(2,3)*(1-F(-1,2)**crossed)
        shifts_checked += trials
    # Check every pair of three-point cycle return laws through every permutation.
    returns = {tuple(sum((a+f[a]) % 4 == z for a in DIGITS) for z in DIGITS)
               for f in CROSSED}
    joins = 0
    for a, b, path, shift in product(returns, returns, frames, DIGITS):
        assert sum(a[i]*b[(shift-path[i]) % 4] for i in DIGITS) >= 2
        joins += 1
    return shifts_checked, joins


def full_charge_controls():
    fs = tuple(permutations(DIGITS))
    rng = Random(776)
    cycles = ((0, 1, 2), (3, 4, 5))
    inner = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]
    tree = [(0, 3), (1, 3), (1, 4), (2, 4), (2, 5)]
    results = []
    for frame_type in (1, 2):
        edges = {}
        for i, e in enumerate(inner+tree):
            choices = CROSSED if i in (0, 3) else fs
            if frame_type == 1:
                edges[e] = permutation_matrix(rng.choice(choices))
            else:
                laws = [permutation_matrix(rng.choice(choices)) for _ in range(3)]
                edges[e] = tuple(tuple(sum(l[a][b] for l in laws)/3 for b in DIGITS)
                                 for a in DIGITS)
        bound, _ = certify_pair(range(6), edges, cycles=cycles)
        assert bound == F(1, 32)
        tab = {(0,)*6: F(1)}
        for (v, w), matrix in edges.items():
            items = [(a, b, x/4) for a, row in enumerate(matrix)
                     for b, x in enumerate(row) if x]
            new = Counter()
            for key, mass in tab.items():
                for a, b, weight in items:
                    k = list(key)
                    k[v], k[w] = (k[v]+a) % 4, (k[w]+b) % 4
                    new[tuple(k)] += mass*weight
            tab = new
        assert len(tab) == 4**6 and sum(tab.values()) == 1
        least = 4**5 * min(tab.values())
        assert least >= bound
        results.append((len(tab), least))
    bad = dict(edges)
    for e in tree[1:]:
        del bad[e]
    assert not certify_pair(range(6), bad, cycles=cycles)[0]
    return results


CORRIDOR = ((1,3,0,2), (1,3,2,0), (1,2,0,3), (2,0,3,1), (1,3,0,2), (3,1,2,0))


def mixed_rows(side, rng):
    """Use a square torus and two separately attached triangles, with a diamond per edge."""
    vid = lambda i, j: (i % side)*side+(j % side)
    base = [(vid(i,j), vid(i+di,j+dj)) for i, j in product(range(side), repeat=2)
            for di, dj in ((0, 1), (1, 0))]
    start = side**2
    for shift in (0, 3):
        triangle = [start+shift+i for i in range(3)]
        base.extend((v, triangle[(i+1) % 3]) for i, v in enumerate(triangle))
        base.extend((v, (shift+i) % start) for i, v in enumerate(triangle))
    outer = []
    next_site = start+6
    for u, v in base:
        a, p, q, b = range(next_site, next_site+4)
        outer.extend(((u,a), (a,p), (p,b), (a,q), (q,b), (b,v)))
        next_site += 4
    return signed_connection_rows(outer, CORRIDOR*(len(outer)//6), rng)


def signed_connection_rows(outer, endpoint_frames, rng):
    """Print a signed cubic network with the specified effective additive incidence frames."""
    physical, crossed = cubic_expansion(outer)
    registers = tuple((2*e+1, 2*e+2) for e in range(len(physical)))
    last = 2*len(registers)
    uses = {}
    for e, (u, v) in enumerate(physical):
        if e in crossed and outer[e][0] > outer[e][1]:
            u, v = v, u
        uses.setdefault(u, []).append((e, tuple(DIGITS)))
        order = endpoint_frames[e] if e in crossed else tuple(-x % 4 for x in DIGITS)
        uses.setdefault(v, []).append((e, order))
    rows = []
    for local in uses.values():
        ports, orders = zip(*local)
        frames = [tuple(port_sign(j)*x % 4 for x in f) for j, f in enumerate(orders)]
        (_, new), last = signed_packet(registers, ports, frames, last)
        rows.extend(tuple(rng.sample(row, 3)) for row in new)
    rng.shuffle(rows)
    return rows


def printed_layouts():
    rng = Random(38721)
    results = []
    for side in (3, 5):
        rows = mixed_rows(side, rng)
        sampler = TwoCycleRootLaw(rows)
        before = quotient(sampler.law)
        charges, edges = suppress_regions(*before)
        assert len(charges) == side**2+6
        assert not core_size(*before) and not core_size(charges, edges)
        assert all(not is_crossed_mixture(p) and crossed_weight(p) == F(1,4)
                   for p in edges.values())
        assert sampler.lower == F(1,512)
        assert not loss(literal_masks(rows), sampler.draw(rng))
        results.append((side, len(charges), len(rows), sampler.lower))
    return results


if __name__ == "__main__":
    print("exact cycle shifts and joined return masses", cycle_controls(), flush=True)
    print("all demands for deterministic and stochastic exterior connections", full_charge_controls(), flush=True)
    print("mixed torus, reduced sites, scored clauses and root floor", printed_layouts(), flush=True)
