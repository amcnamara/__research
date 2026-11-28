"""Check affine trellis masses, conditional draws and connected guarded path instances."""

from fractions import Fraction as F
from itertools import product
from random import Random

from affine_path_uniform_filter import guarded
from check_affine_xor_path_evidence import satisfies
from random_column_bases_on_affine_sat import columns_of
from reading_one_affine_path_syndrome import evidence
from trellis_for_affine_path_evidence import SyndromeTrellis, profile, row_connected_order, row_separator_order


def small_systems():
    rng = Random(61047)
    systems = draws = branch_masses = 0
    for n in range(8):
        for _ in range(10):
            equations = [(rng.randrange(1 << n), rng.randrange(2)) for _ in range(rng.randrange(n+3))]
            candidates = [x for x in range(1 << n) if satisfies(equations, x)]
            order = rng.sample(range(n), n)
            for p in (F(0), F(1, 3), F(1, 2), F(3, 4), F(1)):
                tree = SyndromeTrellis(n, equations, p, order)
                w0, w1 = tree.weights
                weights = {x: w0**(n-x.bit_count())*w1**x.bit_count() for x in candidates}
                assert tree.total == sum(weights.values())
                if candidates and 0 < p < 1:
                    assert [len(s) for s in tree.backward] == [1 << w for w in tree.widths]
                for j in range(n):
                    correct = tuple(sum(v for x, v in weights.items() if (x >> j) & 1 == b) for b in (0, 1))
                    assert correct == tree.branch_masses(j)
                    branch_masses += 2
                if tree.total:
                    for _ in range(3):
                        assert weights.get(tree.draw(rng), 0) > 0
                        draws += 1
                systems += 1
    return systems, branch_masses, draws


def edge_formula(edges, no_instance, copies):
    """Use one private first literal per graph edge and the two endpoint literals last."""
    sites = max(max(edge) for edge in edges)+1
    old = []
    for i, (u, v) in enumerate(edges):
        variables = sites+i+1, u+1, v+1
        for j in range(copies):
            signs = j % 8 if no_instance else 0
            old.append(tuple(-a if signs >> k & 1 else a for k, a in enumerate(variables)))
    return old


def old_chain_partition(edges, old, p):
    """Independently sum helpers, private first literals, and the two-state old path."""
    count = len(old)//len(edges)
    active, inactive = (p.denominator-p.numerator)**4, p.numerator**4
    calibration = len(old)//32
    guarded_count = 2*len(old)+calibration
    by_switch = []
    for switch in (0, 1):
        mass = [1, 1]
        for i in range(len(edges)):
            group = old[i*count:(i+1)*count]
            transfer = [[0]*2 for _ in range(2)]
            for x, y, private in product((0, 1), repeat=3):
                local = 1
                for a, b, c in group:
                    no_a = switch and not (private ^ (a < 0))
                    no_bc = not ((x ^ (b < 0)) or (y ^ (c < 0)))
                    local *= active*((inactive if no_a else active)+(inactive if no_bc else active))
                transfer[x][y] += local
            mass = [sum(mass[x]*transfer[x][y] for x in (0, 1)) for y in (0, 1)]
        by_switch.append(sum(mass)*(active if switch else inactive)**calibration*
                         p.numerator**(3*guarded_count))
    return tuple(reversed(by_switch))  # First syndrome coordinate is one minus the switch.


def shuffle_rows(rows, n, rng):
    restore = rng.sample(range(n), n)
    shuffled = []
    for mask, rhs in rows:
        transformed = 0
        while mask:
            low = mask & -mask
            transformed |= 1 << restore[low.bit_length()-1]
            mask ^= low
        shuffled.append((transformed, rhs))
    rng.shuffle(shuffled)
    return shuffled, restore


def chain_control(length, copies, no_instance, rng):
    edges = [(i, i+1) for i in range(length)]
    old = edge_formula(edges, no_instance, copies)
    assert len(old) % 32 == 0
    old_sites = max(abs(v) for row in old for v in row)
    switch = old_sites+1
    clauses = guarded(old, old_sites, len(old)//32)
    n = 7*len(clauses)
    rows = evidence(clauses)
    shuffled, restore = shuffle_rows(rows, n, rng)
    columns = columns_of(shuffled, n)
    row_order = row_connected_order(columns)
    naive = max(profile(columns, range(n))[0])
    found = max(profile(columns, row_order)[0])
    canonical = max(profile(columns, restore)[0])
    rank = len(rows)
    assert n-rank == 2*length+1+len(old)+1
    assert switch == 2*length+2
    for p, order in ((F(1, 4), row_order), (F(1, (1 << 90)+1), restore)):
        tree = SyndromeTrellis(n, shuffled, p, order)
        expected = old_chain_partition(edges, old, p)
        assert tree.branch_masses(restore[0]) == expected
        if p < F(1, 4):
            assert expected[0 if no_instance else 1]*(1 << (6*len(old))) < sum(expected)
        assert satisfies(shuffled, tree.draw(rng))
    print(f"{n} coordinates, rank {rank}, nullity {n-rank}, scrambled width {naive}, "
          f"row-BFS width {found}, printed width {canonical}, {'NO' if no_instance else 'YES'}.")
    return found


def separator_controls():
    widths = []
    for height in range(2, 8):
        rows = (1 << height)-1
        columns = [(1 << v) | (1 << ((v-1)//2)) for v in range(1, rows)]
        columns.extend(1 << v for v in range(rows//2, rows))
        equations = [(sum(1 << j for j, col in enumerate(columns) if (col >> i) & 1), 0)
                     for i in range(rows)]
        order = row_separator_order(columns, 1)
        assert order is not None
        width = max(profile(columns, order)[0])
        assert width <= height
        tree = SyndromeTrellis(len(columns), equations, F(1, 2), row_separator_size=1)
        assert tree.probability == F(1, 1 << rows)
        widths.append(width)
    cycle = [3, 6, 12, 9]
    assert row_separator_order(cycle, 1) is None
    assert row_separator_order(cycle, 2) is not None
    return widths


if __name__ == "__main__":
    print("Small systems, branch masses and draws:", *small_systems())
    print("Recursive one-row separator widths:", separator_controls())
    rng = Random(3179)
    chain_control(32, 1, False, rng)
    chain_control(4, 8, True, rng)
