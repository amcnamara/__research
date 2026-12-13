"""Two actual signed clause streams, and exact controls on their lift choices."""
from collections import Counter
from itertools import product
from math import comb
from sys import argv

import networkx as nx

from check_five_consecutive_planes_on_a_hidden_circulation import (
    circulation, divergence, torus,
)
from check_signed_joint_pins_on_five_parallel_planes import formula_with_offsets
from choosing_the_prime_lift_before_the_first_public_pair import (
    acquired, force, lift_flow, solve,
)
from compressed_public_address_on_a_verified_sat_assignment import Field, Selector
from recover_a_public_pair_from_five_parallel_planes import read as middle
from recover_noncentral_prime_offsets_from_received_signed_dependencies import (
    flow, network, solve as unique,
)

ROWS = {
    'Z': (-2, 3, 5, -5, 1, 0),
    'P': (-2, 4, 5, -5, -4, 2),
    'D': (-2, 1, 5, -5, -3, 2),
    'R': (-2, 3, 5, -5, -3, 2),
    'T': (-2, 4, 5, -5, 1, 0),
    'U': (-2, 3, 5, -5, -4, 2),
}


def layout(q, copies, blocked):
    """One or more six-column strips. H edges wrap with a shear."""
    assert q >= 7 and q % 2 == 1
    width = 6*copies
    n, edges, M, _ = circulation(width, 13, width*q)
    yes = "ZPDP" + "RP"*((q-7)//2) + "DPZ"
    b = [0]*n
    true = [0]*n
    for k in range(copies):
        for i, letter in enumerate(yes):
            u = width*((i+2*k) % q)+6*k
            b[u:u+6] = ROWS[letter]
            true[u:u+6] = ROWS[letter]
            if i % 2:
                true[u+2], true[u+3] = -8, 8
    assert not sum(b) and not sum(true)
    # Supply the prescribed charges directly via unrestricted horizontal
    # prefix sums. No satisfying word enters the writing of the equations.
    offsets = [0]*len(edges)
    total = 0
    for i, x in enumerate(b):
        total += x
        offsets[2*i] = total
    if blocked:
        offsets[3] += 1    # V at the second site in the first strip
        b[1] += 1
        b[width+1] -= 1
        assert tuple(b[:6]) == ROWS['T']
        assert tuple(b[width:width+6]) == ROWS['U']
    assert divergence(n, edges, offsets) == b
    return M, edges, b, true, offsets


def relax(word, cycle, pin=None):
    """Continuous switch relaxation after imposing the vertical-pair equalities.

    Equivalent to enlarging one directed capacity of each free pair by 13.
    Each integral flow is checked before interpreting the surplus fractionally.
    """
    b = [x for r in word for x in ROWS[r]]
    n = len(b)
    assert sum(b) == 0
    E = [(i, i+1) for i in range(n) if i % 6 != 5]
    E += [(i, (i+6) % n) for i in range(n if cycle else n-6)]
    G = nx.DiGraph()
    for u, v in E:
        G.add_edge(u, v, capacity=2)
        G.add_edge(v, u, capacity=2)
    for i in range(len(word)):
        u = 6*i+2
        if pin is not None and pin[0] == i:
            b[u] -= 13*pin[1]
            b[u+1] += 13*pin[1]
        else:
            G[u][u+1]['capacity'] += 13
    for u, x in enumerate(b):
        G.nodes[u]['demand'] = -x
    y = nx.min_cost_flow(G)
    for i, j, data in G.edges(data=True):
        assert isinstance(y[i][j], int) and 0 <= y[i][j] <= data['capacity']
    values = [y[u][v]-y[v][u] for u, v in E]
    assert divergence(n, E, values) == b
    for k, (u, v) in enumerate(E):
        if values[k] > 2:
            assert u % 6 == 2 and v == u+1 and values[k] <= 15
            assert pin is None or pin[0] != u//6
            # Move the surplus into a common lift parameter at both sites.
            b[u] -= values[k]-2
            b[v] += values[k]-2
            values[k] = 2
    assert max(map(abs, values)) <= 2 and divergence(n, E, values) == b


def patches():
    count = 0
    for word in ('ZPDPDPZ', 'TUDPDPZ', 'ZPDPRPDPZ', 'TUDPRPDPZ',
                 'RPDPZZPDPR', 'RPDPZTUDPR', 'PRP', 'RPR'):
        cycle = len(word) in (7, 9)
        positions = range(len(word)) if cycle else range(1, len(word)-1)
        for i, j in product(positions, range(2)):
            relax(word, cycle, (i, j))
            count += 1
    for word in ('DPZZPD', 'DPZTUD', 'P', 'R'):
        relax(word, False)
        count += 1
    print("verified interval-flow certificates", count)


def growing():
    for q, copies in ((7, 1), (9, 1), (7, 2), (11, 1), (17, 2), (19, 3), (23, 3)):
        for blocked in (False, True):
            M, E, b, truth, offsets = layout(q, copies, blocked)
            n = len(b)
            assert flow(E, b) is None and sum(b) == 0
            assert sum(abs(x) == 5 for x in b) == 2*q*copies
            choices = force(E, b)
            if blocked:
                assert choices is None
            else:
                assert choices == [[x] for x in truth]
                assert divergence(n, E, lift_flow(E, b)) == truth
                assert sum(x != y for x, y in zip(b, truth)) == (q-1)*copies
            rows = [{j+1: a for j, a in row.items()} for row in M]
            for r, z in zip(rows, offsets):
                if z % 13:
                    r[0] = z % 13
            hidden = network(13, rows, n+1)
            assert hidden and len(hidden[1]) == n
            assert (lift_flow(*hidden) is None) == blocked
        print("order, strips, vertices, balanced possibilities, pins forced",
              q, copies, n, comb(2*q*copies, q*copies), 2*q*copies)


def old_control():
    n, E, M, _ = torus(7, 13)
    h = n//2

    def weight(u, v):
        if h//2 in (u, v):
            return 2 if u != h//2 else -2
        if h+h//2 in (u, v):
            return -2 if u != h+h//2 else 2
        return 2*(int(u < h)-int(v < h))

    offsets = [weight(*edge) for edge in E]
    b = [(x+6) % 13-6 for x in divergence(n, E, offsets)]
    lifts = [list(v) for v in product(
        *[[k for k in range(-8, 9) if (k-u) % 13 == 0] for u in b])]
    assert len(lifts) == 4 and sum(not sum(y) for y in lifts) == 2
    assert sum(flow(E, y) is not None for y in lifts) == 1
    raw, _, _ = formula_with_offsets(M, 13, 681, offsets)
    assert not unique(raw)
    assert solve(raw)
    print("old balance control, direct lift enumeration already sufficient", len(raw))


def literal():
    seen = None
    for blocked in (False, True):
        M, E, b, truth, offsets = layout(7, 1, blocked)
        raw, start, pairs = formula_with_offsets(M, 13, 7341, offsets)
        if seen is not None:
            assert pairs == seen
        seen = pairs
        assert not middle(raw) and not unique(raw)
        chart, ends, charges = acquired(raw)
        assert sorted(map(abs, b)) == sorted(map(abs, charges))
        assert len(E) == len(ends) and chart[0] == 13
        assert flow(ends, charges) is None
        bits = force(ends, charges)
        word = solve(raw)
        assert (bits is None) == (word is None) == blocked
        print("blocked, sites, rows, pairs, demands", blocked, len(start),
              len(raw), len(pairs), Counter(charges))
        if blocked:
            continue
        assert [len(v) for v in bits] == [1]*len(b)
        assert word.keys() == start.keys()
        assert all(any(word[abs(x)] == int(x > 0) for x in row) for row in raw)
        print("differences from prefix generator", sum(start[k] != v for k, v in word.items()))
        for sign in (0, 1):
            result = Selector(word, raw, sign)
            if not sign:
                field = Field(result.Q)
            point = [0, 1]*19+[2]
            direction = [0]*39
            direction[1] = 1
            hit = result.dense(field, point, direction, 7)
            assert hit
            h = hit & -hit
            h = min(h, field.rotation(h), field.rotation(field.rotation(h)))
            w, tie, stitch = result.address_rows(field, point, direction, 7, h)
            assert sum(w) == 2 and tie == stitch and any(tie)
            print("labels, field, sign, symbol, responses", result.labels,
                  result.Q, sign, hit, w, tie, stitch)


if __name__ == "__main__":
    patches()
    growing()
    old_control()
    literal()
    if "--shorter" in argv:
        from check_interleaved_public_pivots_and_the_ternary_charge import shorter
        shorter()
