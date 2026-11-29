"""Exact split-block couplings on the signed four-corner TiledGrid reward table."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

from known_order_frustrated_grid_sampler import PhysicalGridCells
from relative_readouts_on_frustrated_grids import TiledGrid
from repeated_connectors_on_the_physical_grid import (
    calibrated_bounds, connector_sweeps, exp_interval, physical_grid_sweeps,
)


B_COST = F(5, 12)
STRONG = 1 << 92  # exp(U) in the finite test


def printed_star(sign):
    """Read the central cell and its connectors from an actual 6x6-corner printer."""
    signs = [i % 2 for i in range(9)]
    signs[4] = sign
    grid = TiledGrid(6, 6, signs, 1)
    cell = grid.cells[4]  # (y,p,f,q)
    sites = {v: (i, j) for i, corners in enumerate(grid.cells) for j, v in enumerate(corners)}
    bonds, ports = [], []
    for (v, w, parity), weight in zip(grid.cut.edges, grid.multiplicities):
        if w in cell:
            v, w = w, v
        if v not in cell:
            continue
        i = cell.index(v)
        if w in cell:
            bonds.append((i, cell.index(w), parity, weight))
        else:
            neighbor, other_corner = sites[w]
            ports.append((i, neighbor, other_corner, parity))
            assert weight == 1
    assert len(bonds) == 4 and len(ports) == 8
    # Globally changing a corner gauge only changes the preferred label on
    # its connectors. Undo the center y gauge to identify the two good A's.
    internal = []
    for state in range(16):
        raw = state ^ sign
        reward = sum(weight for i, j, p, weight in bonds if ((raw >> i ^ raw >> j) & 1) == p)
        y, p, f, q = [(state >> i) & 1 for i in range(4)]
        assert reward == 4*(y == p) + 4*(p == f) + (y == q) + (f != q)
        internal.append(reward)
    role_counts = Counter((i == 3, j == 3) for i, _, j, _ in ports)
    assert role_counts == {(False, False): 4, (False, True): 2, (True, False): 2}
    return internal, ports


def normalized(weights):
    total = sum(weights)
    return tuple(F(w, total) for w in weights)


def tv(left, right):
    return sum(abs(p-q) for p, q in zip(left, right)) / 2


def transport_a(left, right):
    """Optimal cost: keep equal atoms, ship residual good-to-good first."""
    surplus = [p-q for p, q in zip(left, right)]
    moved = sum(max(d, 0) for d in surplus)
    cheap = min(max(surplus[0], 0), max(-surplus[7], 0))
    cheap += min(max(surplus[7], 0), max(-surplus[0], 0))
    cost = 4*moved - 3*cheap
    # Independent tree metric formula: the good leaves have length 1/2,
    # their common stem length 3/2 and each of the six bad leaves length 2.
    tree = (abs(surplus[0]) + abs(surplus[7]) + 3*abs(surplus[0]+surplus[7])) / 2
    tree += 2 * sum(abs(d) for d in surplus[1:7])
    assert cost == tree
    return cost


def conditional_tables(sign, connector):
    internal, ports = printed_star(sign)
    full, a_rows, b_rows = {}, {}, {}
    for env in range(256):
        # Actual exterior bits are indexed by the eight printed edges. Their
        # eight far endpoints are distinct. All corner labels are realizable.
        weights = []
        for x in range(16):
            raw = x ^ sign
            score = sum(((raw >> i ^ env >> e) & 1) == parity
                        for e, (i, _, _, parity) in enumerate(ports))
            weights.append(STRONG ** internal[x] *
                           connector.numerator ** score * connector.denominator ** (8-score))
        full[env] = normalized(weights)
        def labels(indices):
            return sum((env >> e & 1) << j for j, e in enumerate(indices))

        a_mask = labels(e for e, port in enumerate(ports) if port[0] != 3)
        b_mask = labels(e for e, port in enumerate(ports) if port[0] == 3)
        for b in range(2):
            key = a_mask, b
            law = normalized(weights[b*8:b*8+8])
            assert a_rows.setdefault(key, law) == law
        for a in range(8):
            key = b_mask, a
            law = normalized((weights[a], weights[a+8]))
            assert b_rows.setdefault(key, law) == law
    assert len(a_rows) == 128 and len(b_rows) == 32
    return full, a_rows, b_rows, ports


def check_single_labels(a_rows, b_rows, connector):
    v = (connector-1)/(connector+1)
    bad = 3*connector**6 / STRONG**3
    a_flips = q_changes = b_flips = owner_changes = 0
    for (mask, q), law in a_rows.items():
        assert sum(law[1:7]) <= bad
        projected = normalized((law[0], law[7]))
        if q == 0:
            other = a_rows[mask, 1]
            assert normalized((other[0], other[7])) == projected
            assert transport_a(law, other) <= 8*bad
            q_changes += 1
        for i in range(6):
            if mask >> i & 1:
                continue
            other = a_rows[mask ^ (1 << i), q]
            other_good = normalized((other[0], other[7]))
            assert tv(projected, other_good) <= v
            assert transport_a(law, other) <= v + 8*bad
            a_flips += 1

    for mask in range(4):
        for a in range(8):
            for j in range(2):
                if not mask >> j & 1:
                    assert tv(b_rows[mask, a], b_rows[mask ^ (1 << j), a]) <= v
                    b_flips += 1
        for left, right in combinations(range(8), 2):
            response = tv(b_rows[mask, left], b_rows[mask, right])
            if (left, right) == (0, 7):
                assert response == 0
            else:
                assert response <= 1
            owner_changes += 1
    return a_flips, q_changes, b_flips, owner_changes


def whole_row(full, ports):
    # Each neighboring cell can independently set either of its two bits on
    # this boundary. Maximize TV over all its pairs and all common exteriors.
    by_neighbor = defaultdict(list)
    for e, (_, neighbor, _, _) in enumerate(ports):
        by_neighbor[neighbor].append(e)
    values = []
    comparisons = 0
    for indices in by_neighbor.values():
        assert len(indices) == 2
        changes = [0, 1 << indices[0], 1 << indices[1], sum(1 << i for i in indices)]
        max_tv = F(0)
        for base in range(256):
            if base & changes[-1]:
                continue
            for i, j in combinations(changes, 2):
                max_tv = max(max_tv, tv(full[base ^ i], full[base ^ j]))
                comparisons += 1
        values.append(max_tv)
    return sum(values), comparisons


def column_bounds():
    # exp(.4)<3/2 gives v<=1/5 uniformly in the stated interval. The bad
    # mass price follows from six losing configurations, two good states
    # and at least 3U in missed rewards. Each adjacent label can change
    # its conditioned good projection by at most v.
    low, high = exp_interval(F(2, 5))
    assert F(7, 5) < low < high < F(3, 2)
    bad = 3*F(3, 2)**6 / STRONG**3
    assert bad < F(1, 1 << 270)
    v = F(1, 5)
    good = 4*(v+8*bad) + 2*B_COST*v
    b = (2*(v+8*bad)+8*bad)/B_COST
    other = (4*(v+8*bad) + 2*B_COST*v + B_COST)/4
    assert good - 32*bad == F(29, 30)
    assert b - 24*bad/B_COST == F(24, 25)
    # The archived residual log-span pays for both conditional-law
    # replacements on at most 9 adjacent split blocks; all further blocks
    # use summed mixed residuals with <=2 receivers per physical cell.
    g, h, span, mixed = calibrated_bounds()
    assert F(64) <= g*h < 64+g
    # For x=(1-lambda)/(1+lambda), gamma=48*x^47/sum(x^(2j),
    # j=0..47). The arithmetic/geometric mean inequality gives gamma<=1;
    # bounding the denominator by 48 gives gamma>=x^47>=1-94*lambda.
    lam = F(1, 1 << 112)
    assert (2559**200000 << 112) < 2560**200000
    gamma_floor = 1-94*lam
    assert exp_interval(gamma_floor**2)[0]**64 > STRONG
    tail = (144*span + 16*mixed)/B_COST
    assert tail < F(1, 1 << 1790)
    assert max(good, b, other) + tail < F(31, 32)
    return good, b, other, tail


def check_public_routes():
    g, _, _, _ = calibrated_bounds()
    last = int(F(2, 5)/g)
    assert last*g <= F(2, 5) < (last+1)*g
    assert physical_grid_sweeps(last, 4) == 64
    for function, repetition in ((connector_sweeps, last), (physical_grid_sweeps, last+1)):
        try:
            function(repetition, 4)
        except ValueError:
            pass
        else:
            raise AssertionError("interior certificate accepted beyond its range")

    class BranchRng(Random):
        def __init__(self, rare):
            super().__init__(901)
            self.rare = rare

        def getrandbits(self, width):
            if self.rare is None:
                return super().getrandbits(width)
            first = int(not self.rare)
            self.rare = None
            return first

    # Exercise the actual draw_word branch selection. A short horizon is
    # exact here since the integer mass table is constant, so a uniform start
    # is already stationary. The normal branch sees a genuine degree-4 cross;
    # the correction branch uses the conservative unshaped degree-4 bound.
    for rare in (False, True):
        table_reads, updates = [], []
        cells, shape = (3, None) if rare else (9, (3, 3))
        pins = {1: 11} if rare else {0: 6, 2: 7, 6: 8, 8: 9}

        def individual(word):
            table_reads.append(word)
            return SimpleNamespace(exact_count=lambda: 7)

        def update(base, site):
            assert site not in pins and not (base >> (4*site) & 15)
            updates.append(site)
            return lambda rng: base | (rng.randrange(16) << (4*site))

        model = SimpleNamespace(cells=cells, cell_shape=shape, booleans=8,
                                connector_repetition=last, individual=individual, update=update)
        with patch("known_order_frustrated_grid_sampler.horizon", return_value=3) as time:
            word = PhysicalGridCells.draw_word(model, BranchRng(rare), pins)
        free = cells-len(pins)
        time.assert_called_once_with(free, 8+16*free+16, 64)
        assert all((word >> (4*i) & 15) == val for i, val in pins.items())
        if rare:
            assert table_reads == [i | (11 << 4) | (j << 8) for j in range(16) for i in range(16)]
            assert not updates
        else:
            assert not table_reads and len(updates) == 3


def main():
    counts = [0]*4
    comparisons = 0
    values = []
    for sign in (0, 1):
        for connector in (F(7, 5), F(3, 2)):
            full, a_rows, b_rows, ports = conditional_tables(sign, connector)
            updates = check_single_labels(a_rows, b_rows, connector)
            counts = [a+b for a, b in zip(counts, updates)]
            if connector == F(7, 5):
                row, pairs = whole_row(full, ports)
                assert F(103, 100) < row < F(104, 100)
                values.append(row)
                comparisons += pairs
    assert values[0] == values[1]
    good, b, other, _ = column_bounds()
    check_public_routes()
    print("A external, A own q, B external and B own A comparisons:", *counts)
    print(f"{comparisons} whole-cell comparisons, full row {float(values[0]):.12f} at log(7/5)")
    print("Leading good A, B and bad A column bounds with local tails:",
          *(f"{float(x):.9f}" for x in (good, b, other)))
    print("Including the calibrated physical residual, every split column is below 31/32.")
    print("Whole-cell draw_word selected 64 on both branches: 3 updates and 256 exact masses.")


if __name__ == "__main__":
    main()
