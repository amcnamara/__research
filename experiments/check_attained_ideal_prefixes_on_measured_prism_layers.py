"""Check many different extendable syndromes at the same cut on signed implication layers."""

from fractions import Fraction as F
from functools import reduce
from math import prod
from operator import xor
from random import Random

from check_measured_rook_graphs_against_two_use_and_syndrome_samplers import position_directions
from check_required_triangles_in_recovered_prism_line_graphs import flip
from check_shared_matching_ports_on_the_numbered_sat_prism import arguments
from check_weighted_order_ideals_on_measured_prism_implications import print_arcs, prior_miss
from shore_syndrome_intersections_on_numbered_sat_prisms import block_profile, kernel_order
from weighted_order_ideals_on_measured_prism_implications import IdealShore


def layered(r):
    """Each row is an antichain. Position j in the next row requires all predecessors i <= j."""
    rng = Random(1316+r)
    n = r*r
    name = rng.sample(range(n), n)
    gauge = [rng.randrange(2) for _ in name]
    arcs = [(name[t*r+i], name[(t+1)*r+j]) for t in range(r-1) for j in range(r) for i in range(j+1)]
    rng.shuffle(arcs)
    job = print_arcs(n, arcs, gauge, probe=name[0])
    d = [0]*n
    d[name[0]] += 1
    for a, b in arcs:
        d[a] += 1
        d[b] += 1
    changes, activity, base = set(), [], F(job.ground_factor)
    cursor = 3
    for u in range(n):
        shifted = rng.randrange(2)
        changes.add(cursor+shifted)
        cursor += 2*max(1, (d[u]-1)//2)
        sign = shifted ^ gauge[u]
        activity.append(F(4)**(1-2*sign))
        base *= F(2)**(2*sign-1)
    flip(job, changes)
    assert cursor == 3+job.source_edges
    return job, name, gauge, arcs, activity, base


def threshold_count(r, name, w):
    # Conditional on the previous initial run m, only positions before m can be used.
    last = [F(0)]*r+[F(1)]
    for t in range(r):
        row = [w[name[t*r+j]] for j in range(r)]
        new = [F(0)]*(r+1)
        for m in range(r+1):
            for k in range(m+1):
                new[k] += last[m]*prod(row[:k])*prod(1+x for x in row[k+1:m])
        last = new
    return sum(last)


def proof_cut(job, r, name, supports, directions, order):
    rank = {edge: i for i, edge in enumerate(order)}
    by_chain = {}
    for u, (tap, _) in enumerate(job.taps):
        edge = (tap-len(job.prism))//12
        by_chain[u], = (col for col in supports if edge in col)
    q = r//2
    pair = [name[r:r+q], name[3*r-q:3*r]]
    side, cut = min(((j, 1+max(rank[e] for e in by_chain[u])) for j in (0, 1) for u in pair[j]),
                    key=lambda p: p[1])
    toggles = set()
    for u in pair[1-side]:
        delta = reduce(xor, (v for e, v in by_chain[u].items() if rank[e] < cut), 0)
        if delta:
            toggles.add(delta)
    assert len(toggles) >= q-1
    # Every subset can be selected, taking all preceding layers and no later layer.
    states = {0}
    for change in toggles:
        states.update([label ^ change for label in states])
    assert len(states) == 2**len(toggles)
    widths, _, _ = block_profile(directions, order)
    assert widths[cut] >= len(toggles)
    return len(states), max(widths)


def check(r):
    job, name, gauge, arcs, w, base = layered(r)
    args = arguments(job)
    sh = IdealShore(*args)
    assert len(sh.poset) == r*r
    assert sh.count == base*threshold_count(r, name, w)
    prior_miss(args)
    rng = Random(481+r)
    for _ in range(4):
        word = sh.draw(None, rng)
        assert all(((word >> u) ^ (word >> v)) & 1 == d for u, v, d in job.checks)
        selected = [((word >> u) & 1) ^ d ^ gauge[j] for j, (u, d) in enumerate(job.taps)]
        assert all(selected[a] >= selected[b] for a, b in arcs)
    _, directions, supports = position_directions(*args)
    natural = list(range(len(directions)))
    grouped, _ = kernel_order(directions)
    tests = [natural, grouped]+[rng.sample(natural, len(natural)) for _ in range(3)]
    results = [proof_cut(job, r, name, supports, directions, order) for order in tests]
    print("layers, joins, attained lower counts and maximum widths", r, len(job.checks), results,
          flush=True)


if __name__ == "__main__":
    for size in (4, 6, 8, 10):
        check(size)
