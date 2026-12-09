"""Verify exposed-bank assignment prices, the signed fiber maps and both numbered repairs."""

from fractions import Fraction
from itertools import permutations, product
from random import Random

from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from coupling_disjoint_sat_stars_at_fixed_bundle_parities import MatchedFiberRepair, TWO_FREE, chosen_bank_mean
from coupling_two_parallel_stars_in_received_sat_parity_fibers import ParallelFiberRepair, best_bank_plan, minimum_bank_assignment
from repairing_scrambled_signed_sat_banks_at_fixed_bundle_parities import ScrambledBankRepair


def signed_map_checks():
    rng = Random(170364)
    prices = prefixes = 0
    for _ in range(96):
        n = 4
        sides = tuple(range(n)), tuple(range(n, 2*n))
        copies = [tuple((i, rng.randrange(2), j, rng.randrange(2)) for i, j in
                        zip(rng.sample(sides[0], n), rng.sample(sides[1], n), strict=True))
                  for _ in range(2)]
        for p, q in product(range(2), repeat=2):
            optimum = None
            for a, b in product(range(2), repeat=2):
                rows = copies[0][2*a:2*a+2] + copies[1][2*b:2*b+2]
                reported, mapping = minimum_bank_assignment(*sides, rows, p ^ q)
                brute = min(Fraction(sum(0 if ((f >> (j-n)) & 1) == 1 ^ s ^ t else 2
                                         for i, s, j, t in rows if perm[i] == j)
                                     + sum(perm[i] != j for i, _, j, _ in rows), 4)
                            for perm in permutations(sides[1]) for f in range(1 << n)
                            if f.bit_count() % 2 == p ^ q)
                assert brute == reported
                optimum = brute if optimum is None else min(optimum, brute)
                reverse = {j: (i, d) for i, j, d in mapping}
                local = [(1 << i, s, 1 << reverse[j][0], t ^ reverse[j][1]) for i, s, j, t in rows]
                counts = {}
                images = set()
                for x in range(1 << n):
                    if x.bit_count() % 2 == p:
                        y = sum((((x >> i) & 1) ^ d) << (j-n) for i, j, d in mapping)
                        assert y.bit_count() % 2 == q
                        images.add(y)
                        counts[x] = sum(((x >> i) & 1) == s and ((y >> (j-n)) & 1) == t for i, s, j, t in rows)
                assert len(images) == 8 and sum(counts.values()) == 8 * reported
                for known in range(16):
                    value = rng.choice(tuple(counts)) & known
                    eligible = [k for x, k in counts.items() if x & known == value]
                    assert chosen_bank_mean(local, 15, p, known, value) == Fraction(sum(eligible), len(eligible))
                    prefixes += 1
                prices += 1
            assert best_bank_plan((0, 1), (0, 1), *copies, p ^ q).price == optimum <= Fraction(n, 8)
    for n in (4, 6, 30):
        rows = tuple((i, 0, n+i, 1) for i in range(n))
        crossed = tuple((i, 1, n+(i+n//2) % n, 0) for i in range(n))
        for parity in (0, 1):
            assert best_bank_plan((0, 1), (0, 1), rows, crossed, parity).price == Fraction(n, 8)
    # Within-half derangements have no common original pairs. A new coordinate
    # bijection can use one original pairing on each half at once.
    first = tuple((i, 0, 30+i, 1) for i in range(30))
    mixed = tuple((i, 0, 30+15*(i//15)+(i+1)%15, 1) for i in range(30))
    assert not {(i,j) for i,_,j,_ in first} & {(i,j) for i,_,j,_ in mixed}
    assert [best_bank_plan((0,1), (0,1), first, mixed, p).price for p in (0,1)] == [0, Fraction(1,2)]
    assert 203 < (2*TWO_FREE-Fraction(15,4)) / (2*TWO_FREE-Fraction(45,8)) < 204
    print("exhaustive independent cost minima, exact prefix means, sharp crossed halves at sizes 4, 6, 30",
          prices, prefixes, flush=True)


def add_star(stars, u, v, order, left_signs, right_signs):
    slots = []
    for a, (b, s, t) in enumerate(zip(order, left_signs, right_signs, strict=True)):
        slots.extend(((-1 if s else 1) * (30*u+a+1), (-1 if t else 1) * (30*v+b+1)))
    stars.append((len(stars), tuple(slots)))


def fixed_stars(stars, fees):
    for j, fee in enumerate(fees):
        u, v = ((0,1), (0,2), (1,2))[j % 3]
        add_star(stars, u, v, range(30), [i % 15 >= fee for i in range(30)], [0]*30)


def unary_cells(cells, fee):
    stars = []
    for cell in range(cells):
        u, v = 3 + 2*cell, 4 + 2*cell
        add_star(stars, u, v, range(30), [0]*30, [0]*30)
        add_star(stars, u, v, range(30), [1]*30, [0]*30)
        add_star(stars, 1, u, range(30), [1]*30, [0]*30)
        for bit in range(5):
            order = sorted(range(30), key=lambda i: ((i+1) >> bit & 1, i))
            add_star(stars, 1, v, order, [0]*30, [i != 0 for i in order])
    fixed_stars(stars, [fee] * (3*cells))
    return stars


def read_unaries(solver, physical):
    """Take unanimous free-literal demands and enumerate two exposed pivots on the opposite group."""
    start = solver.named.canonical(physical)
    word = start & solver.named.fiber.pinned
    fixed = {}
    by_pair = {}
    for k, nodes in enumerate(solver.named.rosters):
        free = [x for x in nodes if x in solver.named.free]
        if len(free) == 2:
            by_pair.setdefault(nodes, []).append(k)
        elif len(free) == 1:
            v, = free
            rows = solver.rows[k]
            candidates = [(i, a ^ 1) for i, a, j, b in
                          (rows if nodes[0] == v else [(j,b,i,a) for i,a,j,b in rows])
                          if (start >> j) & 1 == b]
            if len(candidates) == 30:
                demands = fixed.setdefault(v, {})
                for i, bit in candidates:
                    assert demands.setdefault(i, bit) == bit
    for v, demand in fixed.items():
        bits = sum(bit << i for i, bit in demand.items())
        assert len(demand) == 30 and ((bits ^ start) & solver.groups[v]).bit_count() % 2 == 0
        word |= bits
    for nodes, stars in by_pair.items():
        u, v = nodes
        assert len(stars) == 2 and u not in fixed and v in fixed
        for arms in product((0, 1), repeat=2):
            demand = {}
            ok = True
            for k, arm in zip(stars, arms, strict=True):
                for i, a, j, b in solver.rows[k][15*arm:15*(arm+1)]:
                    if (word >> j) & 1 == b and demand.setdefault(i, a ^ 1) != a ^ 1:
                        ok = False
            if ok:
                bits = sum(bit << i for i, bit in demand.items())
                if ((bits ^ start) & solver.groups[u]).bit_count() % 2:
                    unused = solver.groups[u] ^ sum(1 << i for i in demand)
                    if not unused:
                        continue
                    bits ^= unused & -unused
                word |= bits
                break
        else:
            raise AssertionError("neither exposed-bank pair extends")
    return solver.native.complete(word)


def unary_replay(cells, fee, decorated):
    stars = unary_cells(cells, fee)
    raw = printed(stars, decorated)
    addresses = tuple(range(len(stars)))
    solver = ParallelFiberRepair(raw, addresses, 1)
    input_bits = {i: 0 for i in range(1, 30*(3+2*cells)+1)}
    for cell in range(cells):
        for j in range(29):
            input_bits[(4+2*cell)*30+j+1] = 1
    start, incoming = raw.complete(solver.named.canonical(input_bits))
    best, coupled, old = solver.compared_words(incoming)
    reverse = MatchedFiberRepair(raw, addresses[::-1], 1).repair(incoming)
    direct, literal = read_unaries(solver, incoming)
    assert cost(raw, literal) == direct == 3*cells*fee
    for result in (coupled, old, reverse):
        assert cost(raw, result.physical) == result.loss
        delta = result.canonical ^ solver.named.canonical(incoming)
        assert not delta & solver.named.fiber.pinned
        assert all((delta & block).bit_count() % 2 == 0 for block in solver.groups.values())
    assert best is coupled and coupled.loss == direct and old.loss == direct + cells
    assert coupled.mean < old.mean and all(plan.price == 0 for plan in coupled.plans)
    if fee == 10:
        assert 16*coupled.loss < 45*len(stars) <= 16*old.loss
    print("two-star clauses with five acquired unary partitions, format, number of cells, pivots, clauses, "
          "incoming, old, coupled, reverse measurement order, direct unary return, both initial prices",
          decorated, cells, len(stars), len(raw.printed), start, old.loss, coupled.loss, reverse.loss,
          direct, old.mean, coupled.mean, flush=True)


def cubic_stars(size, fees):
    rng = Random(1)
    stars = []
    edges = [(v, (v+1) % size) for v in range(size)] + [(v, v+size//2) for v in range(size//2)]
    for u, v in edges:
        for copy in (0, 1):
            perm = [rng.sample(range(15), 15) for _ in range(2)]
            order = [15*((j//15) ^ copy) + perm[j//15][j%15] for j in range(30)]
            signs = [(rng.randrange(2), rng.randrange(2)) for _ in range(30)]
            add_star(stars, u+3, v+3, order, *zip(*signs, strict=True))
    add_star(stars, 1, 3, range(30), [1]*30, [0]*30)
    fixed_stars(stars, fees)
    return stars


def cubic_replay(size, fees, decorated):
    stars = cubic_stars(size, fees)
    raw = printed(stars, decorated)
    addresses = tuple(range(len(stars)))
    solver = ParallelFiberRepair(raw, addresses, 1)
    _, incoming = raw.complete(solver.named.canonical(dict.fromkeys(range(1, 30*(size+3)+1), 0)))
    best, coupled, old = solver.compared_words(incoming)
    for result in coupled, old:
        assert cost(raw, result.physical) == result.loss
    assert len(coupled.plans) == size // 2 and all(p.price == Fraction(15,4) for p in coupled.plans)
    assert old.matched == () and best.loss == min(old.loss, coupled.loss)
    threshold = Fraction(45*len(stars), 16)
    if size == 6:
        assert old.loss < threshold <= coupled.loss
    else:
        assert coupled.bound < threshold < old.mean
    try:
        ScrambledBankRepair(raw, addresses, 1)
    except ValueError as exc:
        assert "inconsistent" in str(exc)
    else:
        raise AssertionError("inconsistent cubic sign charts accepted")
    print("all doubled cubic edges, format, free size, pivots, clauses, old and new actual scores, "
          "old exact mean, new exact mean, worst bound, cutoff",
          decorated, size, len(stars), len(raw.printed), old.loss, coupled.loss,
          float(old.mean), float(coupled.mean), float(coupled.bound), float(threshold), flush=True)


if __name__ == "__main__":
    signed_map_checks()
    for fmt in False, True:
        unary_replay(1, 0, fmt)
        unary_replay(1, 10, fmt)
        unary_replay(3, 10, fmt)
        cubic_replay(6, (15,15,15,10), fmt)
        cubic_replay(64, (15,15,15), fmt)
