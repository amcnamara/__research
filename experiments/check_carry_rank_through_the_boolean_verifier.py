"""Verify the literal quadratic chart, upstream decoding and the count-divisibility bound."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from carry_rank_through_the_boolean_verifier import (
    CompiledVerifierWitnesses, LiteralQuadraticFiber, UniformOrChainWitnesses,
)
from check_single_order_quaternary_witnesses import clause_cost
from quadratic_root_rank_for_closed_additions import QuadraticFiber
from recovering_quaternary_addition_from_signed_packets import DIGITS, PacketTable, signed_packet
from single_order_quaternary_witnesses import DirectPacket, TILE


def clause(sites, word):
    return tuple(-v if word >> j & 1 else v for j, v in enumerate(sites))


def site_words():
    checked = lifted = 0
    names = (2, 5, 7)
    for forbidden in range(256):
        rows = [clause(names, w) for w in range(8) if forbidden >> w & 1]
        fiber = LiteralQuadraticFiber(rows + [r[::-1] for r in rows], names=names)
        assert fiber.helper_count == (forbidden.bit_count() == 1)
        expected = set()
        for w in range(8):
            named = sum(((w >> i) & 1) << (v-1) for i, v in enumerate(names))
            target = int(not forbidden & (1 << w))
            assert sum(fiber.residual(w | (h << 3)) == (0, 0)
                       for h in range(1 << fiber.helper_count)) == target
            if target:
                expected.add(named)
            checked += 1 << fiber.helper_count
        assert fiber.count() == len(expected)
        assert {fiber.unrank(i) for i in range(fiber.count())} == expected
        assert fiber.outside(expected) is None
        if expected:
            kept = expected.pop()
            assert fiber.outside(expected) == kept
        lifted += fiber.count()
    for rows, count in [(((2, -2, 7),), 4), (((2, 2, 2),), 1),
                        (((2, 2, -7), (-2, 7, 7)), 2)]:
        assert LiteralQuadraticFiber(rows).count() == count
    return checked, lifted


def packets():
    rng = Random(58021)
    registers = [(2*i+1, 2*i+2) for i in range(4)]
    frames = tuple(permutations(DIGITS))
    candidates = unrankings = 0
    for _ in range(24):
        groups = []
        last = 8
        for ports in ((0, 1, 2), (0, 2, 3), (0, 1, 3)):
            group, last = signed_packet(registers, ports, [rng.choice(frames) for _ in ports], last)
            groups.append(group)
        rows = [tuple(rng.sample(r, 3)) for _, group in groups for r in group]
        rng.shuffle(rows)
        fiber = LiteralQuadraticFiber(rows)
        tables = [PacketTable(registers, ports, group) for ports, group in groups]
        expected = set()
        for digits in product(DIGITS, repeat=4):
            candidates += 1
            if any(p.outputs[4*digits[p.ports[0]]+digits[p.ports[1]]] != digits[p.ports[2]]
                   for p in tables):
                continue
            named = sum(d << (2*j) for j, d in enumerate(digits))
            for p in tables:
                named |= p.lift(digits)
            assert not clause_cost(rows, named)
            expected.add(named)
        assert fiber.count() == len(expected)
        assert {fiber.unrank(i) for i in range(fiber.count())} == expected
        unrankings += len(expected)
    rows = [r for j, ports in enumerate(TILE) for r in DirectPacket(ports).rows(8, j)]
    fiber = LiteralQuadraticFiber(rows)
    assert fiber.rank == 5 and fiber.count() == 2
    assert all(not clause_cost(rows, fiber.unrank(i)) for i in range(2))
    return candidates, unrankings, fiber.rank


def printed_verifiers():
    rng = Random(473)
    positive = ((7, -2, 10),)
    negative = tuple(clause((2, 7, 10), w) for w in range(8))
    stats = Counter()
    rows_report = []
    for formula in (positive, negative):
        cases = [sum(((w >> i) & 1) << (v-1) for i, v in enumerate((2, 7, 10))) for w in range(8)]
        expected = {w for w in cases if not clause_cost(formula, w)}
        for guard in (None, "input", "output"):
            source = CompiledVerifierWitnesses(formula, guard)
            rows = [tuple(rng.sample(r, 3)) for r in source.rows]
            rng.shuffle(rows)
            checked = CompiledVerifierWitnesses(formula, guard, rows=rows)
            assert checked.count() == len(expected)+len(checked.references)
            outputs = set()
            words = set()
            for j in range(checked.count()):
                named = checked.unrank(j)
                words.add(named)
                assert not clause_cost(rows, named)
                answer = checked.decode(named)
                assert (answer is None) == (j < len(checked.references))
                if answer is not None:
                    outputs.add(answer)
                stats["complete row scores"] += len(rows)
                stats["decoded words"] += 1
            assert outputs == expected and len(words) == checked.count()
            answer = checked.witness()
            if expected:
                old, named = answer
                assert old in expected and checked.decode(named) == old
            else:
                assert answer is None
            assert checked.draw(rng) in words
            rows_report.append((len(formula), guard, len(rows), checked.chart.rank, checked.count()))
            if guard is None and len(formula) == 1:
                literal = LiteralQuadraticFiber(rows)
                assert literal.helper_count == 0
                assert all(literal.residual(w) == (0, 0) for w in words)
                direct = (literal.dimension, literal.low_rank, literal.radical_rank,
                          len(literal.basis), literal.free_radical_bits, literal.rank)
                assert direct == (2356, 1728, 176, 452, 0, 400)
                try:
                    CompiledVerifierWitnesses(formula, guard, rows=rows[:-1])
                except ValueError:
                    pass
                else:
                    raise AssertionError("accepted a missing source row")
                try:
                    checked.decode(1 << checked.printer.width)
                except ValueError:
                    pass
                else:
                    raise AssertionError("accepted an out-of-range word")
    return stats, rows_report, direct


def valuation(n):
    return (n & -n).bit_length()-1


def divisibility():
    counts = odd = 0
    for d in range(1, 5):
        linear = [sum(1 << w for w in range(1 << d) if w >> i & 1) for i in range(d)]
        base = [(1 << (1 << d))-1, *linear, *(a & b for a, b in combinations(linear, 2))]
        polynomials = [0]
        for monomial in base:
            polynomials.extend([p ^ monomial for p in polynomials])
        selected = polynomials if d <= 3 else Random(23183).sample(polynomials, 220)
        for p, q in product(selected, repeat=2):
            n = (1 << d)-(p | q).bit_count()
            if not n:
                continue
            for f in (0, 1, 4):
                total = n << f
                v = valuation(total)
                assert v >= f+max(0, (d+1)//2-2)
                assert total <= 1 << (4+2*v-f)
                counts += 1
    a, b = 2, 3
    for k in range(1, 129):
        if k > 1:
            a, b = b, 3*b+2*a
        assert b % 2 and b >= 3**k
        assert (7**k+2) % 2 and valuation(7**k+1) == (3 if k % 2 else 1)
        if 3 <= k <= 7:
            ring = tuple((i+1, k+i+1, (i+1) % k+1) for i in range(k))
            assert sum(not clause_cost(ring, w) for w in range(1 << (2*k))) == b
        if k <= 3:
            isolated = tuple((3*j+1, -3*j-2, 3*j+3) for j in range(k))
            chart = LiteralQuadraticFiber(isolated)
            assert (chart.rank, len(chart.basis), chart.count()) == (2*k, 4*k, 7**k)
        odd += 1
    return counts, odd


def uniform_padding():
    fibers = scored = 0
    rng = Random(5771)
    for k in range(2, 7):
        lift = UniformOrChainWitnesses(k)
        mask = (1 << k)-1
        quadratic = QuadraticFiber(2*k, 1, lambda z: (0, ((z & mask) & (z >> k)).bit_count() % 2))
        assert quadratic.rank == 1 and quadratic.count() == (1 << (k-1))*((1 << k)+1)
        # The zero input vector has two reference outputs and every other input has one.
        labels = Counter()
        for x, y in product(range(1 << k), repeat=2):
            if (x & y).bit_count() % 2:
                continue
            label = (x, int(not x and (y & 1)))
            labels[label] += 1
            fibers += 1
        assert len(labels) == (1 << k)+1 and set(labels.values()) == {1 << (k-1)}
        if k <= 3:
            source = CompiledVerifierWitnesses(lift.formula)
            named = Counter(lift.decode(x, y) for x, y in product(range(1 << k), repeat=2)
                            if not (x & y).bit_count() % 2)
            assert set(named) == {source.unrank(i) for i in range(source.count())}
            assert set(named.values()) == {1 << (k-1)}
            for word in named:
                assert not clause_cost(source.rows, word)
                scored += len(source.rows)
            assert lift.draw(rng) in named
    return fibers, scored


if __name__ == "__main__":
    print("ternary helper assignments and unrankings", site_words(), flush=True)
    print("arbitrary framed digit candidates, unrankings and tile rank", packets(), flush=True)
    print("complete verifiers, original decodes and direct literal chart", printed_verifiers(), flush=True)
    print("quadratic divisibilities and growing counts", divisibility(), flush=True)
    print("uniform padded fibers and named source scores", uniform_padding(), flush=True)
