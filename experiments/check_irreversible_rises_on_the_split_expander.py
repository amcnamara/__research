"""Check the protected guard edge, its native one-row insertion and the physical odds."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from anchored_independent_center_trap import zero_gauge
from check_passive_packet_sample import components, subsets
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from interior_selector_marginal import IDENTITY, W, bridge, mul, private
from irreversible_rises_on_the_split_expander import guard_pairs, protected_edges, rises
from passive_clause_packet_controls import printed_rows, truths
from split_core_passage_transcript import loss_at, row_test
from two_block_raw_spin_search import private_ports
from walking_after_mandatory_occurrence_splitting import SplitRows


def local_updates():
    # Literal printed pads 9,10,11 choose the failing representative at each descent.
    clauses = [(2, 5, 6), (-3, 7, 8)]
    for j in range(1, 4):
        clauses.extend([(-j, j+1, 8+j), (-j, j+1, -8-j)])
    marked = equal = 0
    for word in range(1 << 11):
        before = rises(word, [(2, 3)])
        for row in clauses:
            mask, corner = row_test(row)
            if word & mask == corner:
                for v in row:
                    after = rises(word ^ (1 << (abs(v)-1)), [(2, 3)])
                    assert after <= before
                    marked += 1
                    equal += before == after
    # Reversing either work polarity enables creation from 11 or 00.
    assert rises(6, [(2, 3)]) == rises(0, [(2, 3)]) == 0
    assert rises(6 ^ 2, [(2, 3)]) == rises(0 ^ 4, [(2, 3)]) == 1
    return marked, marked-equal


def gate_sum(lam, selector, values):
    return sum(lam**printed_rows(selector, g, values).count(0) for g in (0, 1))


def joined_transfer(selectors, values, repeat, spacer):
    connector = bridge(spacer)
    blocks = [mul(private(1), connector)] * (6*repeat)  # six active raw-pin selectors
    for selector, triple in zip(selectors, values):
        choices = []
        for gate in (0, 1):
            current = IDENTITY
            for bit in printed_rows(selector, gate, triple):
                for _ in range(repeat):
                    current = mul(current, mul(private(bit), connector))
            choices.append(current)
        blocks.append([[a+b for a, b in zip(x, y)] for x, y in zip(*choices)])
    # The shifted exterior bridge exercises all nine open endpoint entries.
    matrix = bridge(spacer, 1)
    for block in blocks:
        matrix = mul(matrix, block)
    return matrix


def literal_lifts():
    rng = Random(89321)
    pairs_checked = lifts = odds = entries = native_steps = 0
    for k in (4, 8, 13):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        gauge, signed, _, _ = zero_gauge(model.printed)
        pairs = guard_pairs(model, k)
        physical_zero = sum(gauge[v+1] << v for v in range(model.sites))
        assert rises(physical_zero, pairs) == 0
        edges = protected_edges(model)
        for left, right in pairs:
            assert (gauge[left], gauge[right]) == (1, 0)
            assert (left, right) in edges
            pairs_checked += 1
        # Every registered choice, including a pad hold on the clones, is legal.
        word = rng.getrandbits(model.sites)
        tests = tuple(map(row_test, model.printed))
        for _ in range(600):
            failed = [i for i, (mask, corner) in enumerate(tests) if word & mask == corner]
            if not failed:
                break
            row = model.printed[rng.choice(failed)]
            new = word ^ (1 << (abs(rng.choice(row))-1))
            assert rises(new, edges) <= rises(word, edges)
            word = new
            native_steps += 1
        for cell, (left, right) in enumerate(pairs):
            # Extract the five old rows from the actual signed clause printer.
            touched = [row for row in signed if any(abs(v) == right for v in row)]
            assert len(touched) == 5
            incidence, owners = private_ports(touched, model.sites)
            raw_indices = {right} | {model.sites+j+1 for j, v in enumerate(owners) if v+1 == right}
            changes = [row for row in incidence if any(abs(v) in raw_indices for v in row)]
            assert len(raw_indices) == 6 and len(changes) == 15
            old_padding = sorted({abs(lit) for row in touched for lit in row if abs(lit) > model.clones})
            assert len(old_padding) == 2
            for mask, dummy in product(range(4), range(2)):
                planted = [0]*model.sites
                for v in model.fibers[4*k+3*cell+3]:
                    planted[v-1] = dummy
                for j, v in enumerate(old_padding):
                    planted[v-1] = (mask >> j) & 1
                original = [bit ^ gauge[v+1] for v, bit in enumerate(planted)]
                raw = original + [original[v] for v in owners]
                edited = [bit ^ (v+1 in raw_indices) for v, bit in enumerate(raw)]
                values = [[truths(row, bits) for row in changes] for bits in (raw, edited)]
                assert all(map(any, values[0])) and sum(not any(t) for t in values[1]) == 1
                tests = list(map(row_test, incidence))
                assert [loss_at(tests, sum(bit << v for v, bit in enumerate(bits)))
                        for bits in (raw, edited)] == [0, 1]
                assert (edited[left-1] ^ gauge[left], edited[right-1] ^ gauge[right]) == (0, 1)
                lifts += 1
                if cell or k != 4:
                    continue
                for lam in (F(1,16), F(1,256), F(1,2**128)):
                    worst = prod(min(gate_sum(lam, s, after)/gate_sum(lam, s, before)
                                     for s in (0, 1))
                                 for before, after in zip(*values))
                    assert worst >= 2*lam/(1+lam)**15
                    odds += 15*2
                for repeat, spacer in ((1, 1), (2, 2)):
                    selectors = rng.choices((0, 1), k=15)
                    before, after = (joined_transfer(selectors, vals, repeat, spacer) for vals in values)
                    lam = F(2559, 2560)**repeat
                    rho = F(W**spacer+2, W**spacer-1)
                    factor = prod(gate_sum(lam, s, v)/gate_sum(lam, s, u)
                                  for s, u, v in zip(selectors, *values))
                    for x, y in zip(sum(before, []), sum(after, [])):
                        assert factor/rho**(162*repeat) <= F(y, x) <= factor*rho**(162*repeat)
                        entries += 1
    return pairs_checked, lifts, odds, entries, native_steps


def joint_defects():
    """Use interacting connected-set weights and a hard cutoff on components."""
    rng = Random(20117)
    q, r = F(1, 2**20), F(1, 64)
    checked = 0
    for n in range(4, 10):
        graph = [set() for _ in range(n)]
        for u, v in combinations(range(n), 2):
            if v == u+1 or (v == u+3 and rng.randrange(3) == 0):
                graph[u].add(v)
                graph[v].add(u)
        delta = max(map(len, graph))
        raw = frozenset(range(0, n, 2))
        weights = {}
        for occupied in subsets(range(n)):
            value = F(1)
            for comp in components(graph, occupied):
                relative = F(1+sum(comp) % 7, 8) if len(comp) <= n//2 else 0
                value *= relative*q**len(comp & raw)*r**len(comp-raw)
            weights[occupied] = value
        z = sum(weights.values())
        factor = q/r*(1+r/(1-delta**2*r))
        for required in subsets(raw):
            mass = sum(weight for occupied, weight in weights.items() if required <= occupied)
            assert mass <= z*factor**len(required)
            checked += 1
    return checked


def constants():
    lam = F(1, 2**21504)
    assert F(1, 32) > lam and (1+F(1,32))**15 < 2
    assert 162 <= 4*2*(5+16)
    assert (2**32*lam)**2 < lam/2**12
    assert 4*64 < 6400 and 6*F(4, 6400-4*64) < F(1, 128)
    # Ratio of switch multiplicities with integer floors, exhaust smaller analogues.
    checks = 0
    alpha = F(1, 4)
    for k in range(64, 384):
        j = int(alpha*k/16)
        assert comb(2*j, j) <= (alpha/2)**j*comb(k//2, j)
        checks += 1
    return checks


def guard_erasures():
    checked = 0
    for start in range(256):
        word = start
        for j in (6, 7, 0, 1, 2, 3, 4):
            if word & (1 << j):
                word |= 1 << ((j+1) % 8)
        assert rises(word, [(6, 7)]) == 0
        checked += 1
    return checked


if __name__ == "__main__":
    print("Legal printed local choices and strict erasures", local_updates())
    print("Guard pairs, native insertions, gate odds, ternary endpoints and registered steps", literal_lifts())
    print("Joint named defects in the interacting gas", joint_defects())
    print("Finite switch multiplicities and compiler constants", constants())
    print("Independent erasure instructions on every guard word", guard_erasures())
