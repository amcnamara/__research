"""Check all-order matching witnesses, literal evidence translations and signed-rank moment bounds."""

from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from affine_path_uniform_filter import guarded
from check_affine_xor_path_evidence import satisfies
from check_trellis_for_affine_path_evidence import edge_formula
from random_column_bases_on_affine_sat import columns_of, coordinate_forms, edge_cells
from reading_one_affine_path_syndrome import evidence, syndrome_word
from readout_frontier import basis_insert
from trellis_for_affine_path_evidence import profile


def basis(columns):
    result = {}
    for v in columns:
        basis_insert(result, v)
    return result


def contains(pivots, v):
    while v:
        i = v.bit_length()-1
        if i not in pivots:
            return False
        v ^= pivots[i]
    return True


def cut_witnesses(edges, units, pairs, before):
    chosen, used = [], set()
    for (u, v), e in zip(edges, pairs):
        if u in used or v in used or (units[u] in before) == (units[v] in before):
            continue
        if units[u] not in before:
            u, v = v, u
        chosen.append(v if e in before else u)
        used.update((u, v))
    return chosen


def exhaustive_orders():
    result = 0
    for edges in ([(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 2), (2, 3)],
                  [(0, 1), (1, 2), (2, 3), (3, 0)]):
        n = 1+max(max(pair) for pair in edges)
        cols = [1 << i for i in range(n)]+[(1 << i) ^ (1 << j) for i, j in edges]
        units, pairs = list(range(n)), list(range(n, len(cols)))
        for order in permutations(range(len(cols))):
            cut = sorted(order.index(i)+1 for i in units)[n//2-1]
            p, s = order[:cut], order[cut:]
            left, right = basis(cols[i] for i in p), basis(cols[i] for i in s)
            common = cut_witnesses(edges, units, pairs, set(p))
            assert all(contains(left, 1 << v) and contains(right, 1 << v) for v in common)
            assert len(set(common)) == len(common) <= len(left)+len(right)-n
            result += 1
    return result


def seven_corner_grid(rng):
    side = 3
    edges = [(u, v) for u in range(side**2) for v in range(u+1, side**2)
             if (v-u == 1 and u//side == v//side) or v-u == side]
    old = edge_cells(edges)
    old_sites = max(abs(v) for clause in old for v in clause)
    clauses = guarded(old, old_sites, len(old)//32)
    forms = coordinate_forms(clauses)
    backbone = 3*len(edges)
    coords = [7*(len(old)//32+2*(8*i+7)+1)+5 for i in range(len(edges))]
    for i, (a, b) in zip(coords, edges):
        assert forms[i] == ((1 << (backbone+a)) ^ (1 << (backbone+b)), 0)
    cuts = {tuple(((x >> a) ^ (x >> b)) & 1 for a, b in edges) for x in range(1 << (side*side))}
    assert len(cuts) == 256
    for _ in range(31):
        values = rng.getrandbits(old_sites+len(old)+1)
        word = syndrome_word(clauses, values)
        assert satisfies(evidence(clauses), word)
        assert tuple((word >> j) & 1 for j in coords) == tuple(
            ((values >> (backbone+a)) ^ (values >> (backbone+b))) & 1 for a, b in edges)
    # Independent exact minimum over every order of the pair-only restriction.
    cols = [(1 << a) ^ (1 << b) for a, b in edges]
    full = (1 << len(cols))-1
    ranks = [len(basis(col for i, col in enumerate(cols) if mask >> i & 1)) for mask in range(full+1)]
    widths = [0]*(full+1)
    for mask in range(1, full+1):
        cut = ranks[mask]+ranks[full ^ mask]-ranks[full]
        widths[mask] = max(cut, min(widths[mask ^ (1 << i)] for i in range(len(cols)) if mask >> i & 1))
    return len(coords), len(cuts), widths[-1]


def printed_translations(rng):
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    checks = toggles = 0
    previous = None
    for no in (False, True):
        old = edge_formula(edges, no, 32)
        old_sites = max(abs(v) for clause in old for v in clause)
        clauses = guarded(old, old_sites, len(old)//32)
        forms = coordinate_forms(clauses)
        slopes = [s for s, _ in forms]
        rows = evidence(clauses)
        h = columns_of(rows, len(forms))
        assert max(x.bit_count() for x in h) <= 3 and max(m.bit_count() for m, _ in rows) <= 3
        if previous is not None:
            assert previous == (h, slopes)
        previous = h, slopes
        units = [slopes.index(1 << v) for v in range(4)]
        pairs = [7*(len(old)//32+2*(32*i)+1)+5 for i in range(len(edges))]
        for j, (u, v) in zip(pairs, edges):
            assert slopes[j] == (1 << u) ^ (1 << v)
        for _ in range(8):
            order = rng.sample(range(len(h)), len(h))
            cut = sorted(order.index(j)+1 for j in units)[1]
            witness = cut_witnesses(edges, units, pairs, set(order[:cut]))
            assert witness and len(witness) <= profile(h, order)[0][cut] == profile(slopes, order)[0][cut]
            for switch_mask in (0, 1 << old_sites):
                left = basis(slopes[j] & ~switch_mask for j in order[:cut])
                right = basis(slopes[j] & ~switch_mask for j in order[cut:])
                assert all(contains(left, 1 << v) and contains(right, 1 << v) for v in witness)
                checks += 1
        for _ in range(8):
            values = rng.getrandbits(old_sites+1+len(old))
            code = syndrome_word(clauses, values)
            blocks = []
            for i in range(len(h)):
                block = rng.getrandbits(23)
                blocks.append(block | (((block.bit_count() ^ (code >> i)) & 1) << 23))
            for v in range(4):
                hot = [i for i, slope in enumerate(slopes) if (slope >> v) & 1]
                assert len(hot) == 4*sum(v+1 in map(abs, c) for c in old)
                other = blocks.copy()
                for j in hot:
                    other[j] ^= 1 << 23
                new_code = sum((b.bit_count() & 1) << j for j, b in enumerate(other))
                assert satisfies(rows, new_code) and new_code == syndrome_word(clauses, values ^ (1 << v))
                assert code & 1 == new_code & 1
                toggles += 1
    return checks, toggles


def diagonal_cost(table, raw_weights):
    p = [F(x**3, sum(y**3 for y in raw_weights)) for x in raw_weights]
    norm = sum(map(sum, table))
    return sum(x*x*norm/table[i][i] for i, x in enumerate(p))


def diagonal_controls(rng):
    signed = quantum = sharp = 0
    for n in range(2, 9):
        for rank in range(1, n+1):
            for _ in range(8):
                u = [[rng.randrange(-2, 3) for _ in range(rank-1)] for _ in range(n)]
                v = [[rng.randrange(-2, 3) for _ in range(rank-1)] for _ in range(n)]
                table = [[4*rank+sum(x*y for x, y in zip(a, b)) for b in v] for a in u]
                weights = [rng.randrange(1, 5) for _ in range(n)]
                renyi = F(sum(w*w for w in weights)**3, sum(w**3 for w in weights)**2)
                assert diagonal_cost(table, weights)*rank >= renyi
                signed += 1
            if n % rank == 0:
                groups = [[int(i % rank == j % rank) for j in range(n)] for i in range(n)]
                assert diagonal_cost(groups, [1]*n)*rank == n
                sharp += 1
    vectors = [(F(1), F(0)), (F(0), F(1)), (F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5))]
    for weights in product((1, 2, 3), repeat=4):
        table = [[weights[i]*sum(a*b for a, b in zip(u, v))**2/2 for v in vectors]
                 for i, u in enumerate(vectors)]
        renyi = F(sum(w*w for w in weights)**3, sum(w**3 for w in weights)**2)
        assert diagonal_cost(table, weights)*2 >= renyi
        quantum += 1
    return signed, quantum, sharp


if __name__ == "__main__":
    rng = Random(391)
    print("Orders with common-unit witnesses:", exhaustive_orders())
    print("Seven-corner grid coordinates, distinct cuts, exact pair-only width:", *seven_corner_grid(rng))
    print("Pinned and unpinned cut checks, whole-output translations:", *printed_translations(rng))
    print("Signed-rank, qubit and sharp block controls:", *diagonal_controls(rng))
