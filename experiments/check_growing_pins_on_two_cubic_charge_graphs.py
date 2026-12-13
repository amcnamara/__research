"""Attack the prefix flags, per-column exclusions and moving defect.

The reader below chooses clauses adaptively. The responding object is
given one row number at a time. A full reply also fixes the observed
indicator for every individual variable in that clause.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

from normalized_cubic_slices_on_a_signed_three_sat_input import holds
from two_injections_for_growing_cubic_charge_demands import Injections, Replies, fit


def honest(p):
    weight = p.size+13*p.k
    x = [1]*weight+[0]*(p.nsites-weight)
    positions = p.positions(x, {})
    ctrl = p.decorate(p.k, x, positions)
    root = (0, 0, 0)
    blank = dict.fromkeys(p.edges, 0)
    flow = {q: fit(p, q, ctrl, set(), blank, root) for q in (3, 5)}
    truth = p.full(ctrl, flow)
    assert truth[2] == p.k
    assert all(holds(c, truth) for c in p.rows)
    assert [w for w in range(p.size, p.size+14)
            if (w+2*p.k) % 15 == 0] == [weight]
    assert not any((w+1) % 15 == 0 for w in range(p.size, p.size+14))


def forced_pairs(p):
    """Classify every pair by the token destinations and sites reserved."""
    agent = Replies(p)
    kinds = Counter()

    def classify(scope):
        tokens, sites = p.reservation(scope, agent.pos)
        assert len(tokens) <= 2 and len(sites) <= 2
        mask = sum(1 << (p.size*s+j) for s, j in tokens)
        bits = sum(1 << i for i in sites)
        kinds[mask, bits] += 1

    for x in p.token:
        classify((x,))
    for row in p.rows[p.begin:]:
        classify(map(abs, row))
    mult = sum(kinds.values())
    assert mult == len(p.token)+len(p.rows)-p.begin
    counts = Counter()
    one = sum(1 << i for i, b in enumerate(agent.x) if b)
    for left, right in combinations_with_replacement(kinds, 2):
        pins, roots = left[0] | right[0], left[1] | right[1]
        assert pins.bit_count() <= roots.bit_count() <= 4
        low = (one & roots).bit_count()
        high = p.nsites-(roots.bit_count()-low)
        assert low <= p.size and p.size+13 <= high
        multiplicity = kinds[left]*kinds[right]*(1 if left == right else 2)
        counts[pins.bit_count(), roots.bit_count()] += multiplicity
    assert sum(counts.values()) == mult**2 and counts[4, 4]
    print("token records, classes, ordered pairs, four destinations",
          mult, len(kinds), mult**2, counts[4, 4])


def compare(agent, attack):
    p = agent.p
    results = [agent.finish(q) for q in (3, 5)]
    for z, q in zip(results, (3, 5)):
        assert sum(z[i] for i in range(6, p.last)) == p.size+q-1
        assert z[2] == 1-p.k
    print(attack, "observations, reserved tokens, sites, dirty rows",
          len(agent.transcript), len(agent.tokens), len(agent.sites), sorted(agent.dirty))


def attacks(p):
    a = Replies(p)
    a.reply(p.exclude[1, 0, 1, 0])
    a.reply(p.exclude[0, 2, 3, p.size+8])
    assert len(a.tokens) == len(a.sites) == 4
    compare(a, 'two exclusions')
    # Follow the answer to the first prefix with the matching edge
    # implication, then query a disjoint zero-token prefix.
    a = Replies(p)
    j = p.size//2
    t = 1, j
    gate = a.reply(p.privates[t, j])
    dest = j if gate[p.edge_bits[t][j]] else j+1
    a.reply(p.links[t, dest])
    a.reply(p.privates[(0, 0), p.size+6])
    assert len(a.tokens) == 2
    compare(a, 'private sums')

    # Chase the old root itself. Choose which graph to query next
    # from a nonpadding indicator in the previous literal response.
    first_row = {owner: i for i, owner in enumerate(p.where) if owner}
    a = Replies(p)
    q = 3
    for _ in range(p.t):
        old = a.root
        row = first_row[q, old]
        z = a.reply(row)
        assert old != a.root and holds(p.rows[row], z)
        q = 3 if z[abs(p.rows[row][0])] else 5
    assert len(a.dirty) == p.t
    compare(a, 'adaptive roots')


def all_capacities():
    n, k = 43, 15
    count = 0
    for _ in (0, 1):
        for r in range(13):
            for b in product((0, 1), repeat=r):
                for q in (3, 5):
                    amount = k+q-1-sum(b)
                    assert 0 <= amount <= n-r
                    assert (1+sum(b)+amount) % q == 0
                    count += 1
    print("all binary reservation strings, signed sector tests", count)
    assert count == 32764


def main():
    all_capacities()
    for sign in range(2):
        p = Injections(sign)
        assert (p.h, p.t, p.size, p.nsites) == (18, 3, 15, 43)
        print('answer, variables, clauses, labels, field degree',
              sign, p.n, len(p.rows), p.L, p.m)
        honest(p)
        forced_pairs(p)
        attacks(p)


if __name__ == '__main__':
    main()
