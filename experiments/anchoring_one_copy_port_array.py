"""Exact cost of a pinned port array in one copy of the doubled incidence source."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from interior_selector_marginal import A, W
from passive_clause_packet_controls import printed_rows, truths
from passive_packet_perfect_sample import PacketRing
from two_block_raw_spin_search import loss, private_ports

BITS = (0, 1)


def profile(rows, owners, ports):
    """Minimum first-copy loss over its central bits at these pinned ports."""
    totals = Counter(owners)
    ones = Counter(owner for owner, bit in zip(owners, ports, strict=True) if bit)
    disagreements = sum(min(ones[i], d-ones[i]) for i, d in totals.items())
    pos = 0
    failed = 0
    for row in rows:
        local = ports[pos:pos+len(row)]
        failed += not any(bit == (lit > 0) for bit, lit in zip(local, row))
        pos += len(row)
    return failed + disagreements


def calibrated_prefix(rows, owners):
    """Flip ports in printed order until the passive pin cost covers minimum active loss."""
    totals = Counter(owners)
    ones = Counter()
    true_counts = [sum(lit < 0 for lit in row) for row in rows]
    failed = true_counts.count(0)
    disagreements = changed = 0
    if not failed:
        return (0,) * len(owners), 0
    for row, true_count in zip(rows, true_counts):
        for literal in row:
            owner = owners[changed]
            old = ones[owner]
            degree = totals[owner]
            disagreements += min(old+1, degree-old-1) - min(old, degree-old)
            ones[owner] += 1
            new_count = true_count + (1 if literal > 0 else -1)
            failed += int(new_count == 0) - int(true_count == 0)
            true_count = new_count
            changed += 1
            excess = changed - failed - disagreements
            if excess >= 0:
                return (1,) * changed + (0,) * (len(owners)-changed), excess
    raise AssertionError("all ones always covers the cost of its failed tests")


def check_pins():
    arrays = changes = 0
    overshoots = set()
    shapes = (((1,),), ((1,), (2,)), ((1,), (1,)), ((1, 2), (1, 2)),
              ((1, 2, 3), (1, 3), (2,)))
    for shape in shapes:
        n = max(max(row) for row in shape)
        for signs in product((-1, 1), repeat=sum(map(len, shape))):
            it = iter(signs)
            rows = [tuple(next(it)*v for v in row) for row in shape]
            if 8*loss((0,)*n, rows) < len(rows):
                continue
            body, owners = private_ports(rows, n)
            values = {}
            for ports in product(BITS, repeat=len(owners)):
                actual = min(loss(x+ports, body) for x in product(BITS, repeat=n))
                assert profile(rows, owners, ports) == actual
                values[ports] = sum(ports)-actual
                arrays += 1
            for p, e in values.items():
                for i, bit in enumerate(p):
                    if not bit:
                        up = p[:i]+(1,)+p[i+1:]
                        assert -1 <= values[up]-e <= 3
                        changes += 1
            anchor, first = calibrated_prefix(rows, owners)
            assert values[(0,)*len(owners)] < 0 <= values[(1,)*len(owners)]
            assert 0 <= first == values[anchor] <= 2
            assert all(values[(1,)*j+(0,)*(len(owners)-j)] < 0 for j in range(sum(anchor)))
            overshoots.add(first)
    assert overshoots == {0, 1, 2}
    return arrays, changes


def homogeneous_weight(word, phase, body, N, lam):
    weight = (lam**sum(word) * (1+lam)**N if phase == 0 else 2**N)
    for clause in body:
        local = truths(clause, word)
        weight *= sum(lam**printed_rows(phase, s, local).count(0) for s in BITS)
    return weight


def doubled_cases():
    entries = cells = 0
    for rows in [((1,), (1,)), ((1,), (-1,))]:
        one, owners = private_ports(rows, 1)
        width = 1+len(owners)
        shifted = [tuple(lit+width if lit > 0 else lit-width for lit in row) for row in one]
        body = one+shifted
        ring = PacketRing.from_clauses(2*width, body, 1, 1, 1)
        N = ring.N
        strong, weak = F(1, 2**256), F(2559, 2560)
        optimum = min(loss(word, one) for word in product(BITS, repeat=width))
        # Trace units at one repetition, one intermediate bridge step, and one probe.
        selector_edges = sum(block.kind == "equality" for block in ring.blocks)
        pairs = ring.n + 5*len(body) + N + 2*selector_edges + 1
        scale = (15*A+5)**(pairs-1)*(9*A+3)
        low, high = (W-1)**pairs*scale, (W+2)**pairs*scale
        for p in product(BITS, repeat=len(owners)):
            v = profile(rows, owners, p)
            totals = [0, 0]
            active_bad = 0
            for central in BITS:
                for free in product(BITS, repeat=width):
                    word = (central,)+p+free
                    for phase in BITS:
                        mass = homogeneous_weight(word, phase, body, N, strong)
                        totals[phase] += mass
                        if phase and loss(free, one) >= 1:
                            active_bad += mass
                        raw = frozenset(i for i, bit in enumerate(word) if bit)
                        selectors = frozenset(range(ring.n, ring.cut_start)) if phase else frozenset()
                        physical = ring.mass(raw | selectors, summed_cuts=True)
                        isolated = homogeneous_weight(word, phase, body, N, weak)
                        assert low*isolated <= physical <= high*isolated
                        entries += 1
            assert totals[0] >= strong**sum(p)
            assert totals[0] <= strong**sum(p)*(1+strong)**(2*N)
            assert totals[1] >= 2**N*strong**(v+optimum)
            assert totals[1] <= 4**N*strong**(v+optimum)
            assert active_bad <= 4**N*strong**(v+1)
            anchor, excess = calibrated_prefix(rows, owners)
            if optimum and p == anchor:
                assert totals[1]/totals[0] <= 4**N*strong**(optimum-excess)
                assert totals[0]/sum(totals) > F(99, 100)
            if not optimum and sum(p) >= v:
                good = (totals[1]-active_bad)/sum(totals)
                assert good > F(99, 100)
            cells += 1
    return entries, cells


if __name__ == "__main__":
    arrays, changes = check_pins()
    entries, cells = doubled_cases()
    print(f"Verified {arrays} exact pinned minima, {changes} single-port changes and "
          f"all three overshoots, {entries} native homogeneous ring comparisons, "
          f"and {cells} doubled pin cells on YES and NO controls.")
