"""Guarded affine recognition, the four reference masses, and full native physical controls."""

from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from random import Random

from affine_path_uniform_filter import guarded
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_physical_gate_graph import body_fixture
from guarded_quartet_physical_path import (
    BITS, Cell, PacketChart, PacketCode, PhysicalPacketPath, boundary_word, from_quartet_clauses,
    gather, host_bound, quartet_code, recognize_quartet, scatter, sites,
)
from helper_summed_affine_switch_walk import quartet_rows
from reading_one_affine_path_syndrome import evidence, loss, syndrome_word
from xor_output_parity_path import ParityPath, ParityStage


def printed_codes(rng):
    checked = 0
    for n in (8, 16):
        k = 455*n//8
        path = list(range(k))
        rng.shuffle(path)
        old = quartet_rows(n)
        rows = guarded(old, 2*n, n//8)
        syndrome_checks = evidence(rows)
        matrix = [(sum(1 << path[j] for j in sites(mask)), rhs) for mask, rhs in syndrome_checks]
        extras = [(a ^ b, x ^ y) for (a, x), (b, y) in zip(matrix[:48], matrix[1:49])]
        augmented = matrix+extras
        rng.shuffle(augmented)
        code = recognize_quartet(tuple(reversed(path)), augmented)
        for _ in range(96):
            word = rng.getrandbits(6*n+1)
            canonical = syndrome_word(rows, word)
            physical = scatter(canonical, path)
            y, shared, packets = code.decode(physical)
            assert y == (word >> (2*n)) & 1
            assert all(shared[i] == (word >> (n+i)) & 1 for i in range(n))
            assert canonical.bit_count() == 3*len(rows)+4*loss(rows, word)
            assert all(((physical & mask).bit_count() % 2) == rhs for mask, rhs in augmented)
            assert code.fixed_word(y) | sum(scatter(packets[i], cell.edges) for i, cell in enumerate(code.cells)) == physical
            assert code.decode(physical ^ (1 << rng.choice(path))) is None
            checked += 1
        damaged = list(matrix)
        damaged[0] = (damaged[0][0], 1 ^ damaged[0][1])
        try:
            recognize_quartet(path, damaged)
        except ValueError:
            pass
        else:
            raise AssertionError("a changed printed ternary check was accepted")
    return checked


class ReferenceControl:
    """Supply just the free empty masses and independent parity odds for the scalar identities."""
    table = PhysicalPacketPath.table

    def __init__(self, code, odds):
        self.code, self.signs = code, 0
        self.free_reference = (F(7, 5), F(13, 11))
        self.reference_pairs = [(1/(1+r), r/(1+r)) for r in odds]
        self._table = cache(self.table)


def reference_masses(rng):
    checked = 0
    for n in (8, 16):
        k, m, r = 455*n//8, 4*n, n//8
        code = quartet_code(tuple(range(k)))
        for odds in ((F(1, 5), F(1, 12)), (F(1, 2**89), F(1, 2**94))):
            path = ReferenceControl(code, odds)
            for b, y in product(BITS, repeat=2):
                ratio = odds[b]
                e, even = ratio**4, 1/(1+ratio)
                a = (1+e)/2
                theta = e*a*a
                factor = (2**n*e**r, (1+theta)**n)[y]
                total = path.free_reference[b]*even**k*ratio**(3*(2*m+r))*2**(n+m)*a**n*factor
                assert PacketChart(path, b, y, {}, {}).reference == total
                for length in (1, n//2, n):
                    roots = {i: rng.randrange(2) for i in range(length)}
                    assert PacketChart(path, b, y, roots, {}).reference == total/2**length
                    if length == n:
                        pins = {}
                        expected = total/2**n
                        for i, cell in enumerate(code.cells):
                            z = boundary_word(cell, roots)
                            local = rng.choice(cell.patterns[y][z])
                            pins[i] = local
                            denominator = sum(ratio**w.bit_count() for w in cell.patterns[y][z])
                            expected *= ratio**local.bit_count()/denominator
                            assert PacketChart(path, b, y, roots, pins).reference == expected
                            checked += 1
                    checked += 1
                checked += 1
    return checked


def reordered_quartets(rng):
    checked = masses = 0
    orders = tuple(permutations(range(3)))
    n = 8
    for choices in ((0,)*4+(2,)*4, (2,)*8, tuple(i % 6 for i in range(n))):
        old = quartet_rows(n)
        for i, j in enumerate(choices):
            block = [tuple(row[v] for v in orders[j]) for row in old[4*i:4*i+4]]
            rng.shuffle(block)
            old[4*i:4*i+4] = block
        native = guarded(old, 2*n, n//8)
        k = 7*len(native)
        order = list(range(k))
        rng.shuffle(order)
        matrix = [(sum(1 << order[i] for i in sites(mask)), rhs) for mask, rhs in evidence(native)]
        rng.shuffle(matrix)
        code = recognize_quartet(tuple(reversed(order)), matrix)
        for _ in range(64):
            decoded = rng.getrandbits(6*n+1)
            z = syndrome_word(native, decoded)
            y, _, _ = code.decode(scatter(z, order))
            assert y == (decoded >> (2*n)) & 1
            assert z.bit_count() == 3*len(native)+4*loss(native, decoded)
            checked += 1
        ahead = sum(orders[j][0] == 0 for j in choices)
        odds = (F(1, 7), F(1, 19))
        path = ReferenceControl(code, odds)
        for b, y in product(BITS, repeat=2):
            r = odds[b]
            e, a = r**4, (1+r**4)/2
            normal = (32*a, 16*a*(1+e*a*a))[y]
            reordered = (16*(1+a*a), 16*a*a*(1+e))[y]
            base = path.free_reference[b]*(1+r)**(-k)*r**(3*len(native))*2**n
            total = base*e**((1-y)*(n//8))*normal**ahead*reordered**(n-ahead)
            assert PacketChart(path, b, y, {}, {}).reference == total
            masses += 1
    old = quartet_rows(n)
    a, b, c = old[0]
    old[0] = (a, -b, c)
    try:
        recognize_quartet(tuple(range(455)), evidence(guarded(old, 2*n, n//8)))
    except ValueError:
        pass
    else:
        raise AssertionError("a duplicated signed suffix left nonconstant boundary sums undetected")
    return checked, masses


def incidence():
    generic = 0
    for j in range(3, 1025):
        assert host_bound(j) <= host_bound(3) < F(121103, 10**6) < F(1, 8)
        generic += 1
    for q in (8, 9, 16, 31, 64, 235, 236):
        side = q//2
        cut = sum(((x < side) != ((x+s) % q < side))
                  for x, y in product(range(q), repeat=2) for s in (2*y, 2*y+1))
        assert cut == 4*side*(q-side) and F(cut, side*q) <= 2+F(2, q)
        nonloops = sum(s % q != 0 for x, y in product(range(q), repeat=2) for s in (2*y, 2*y+1, 2*x, 2*x+1))
        assert nonloops == 4*q*(q-1)
    # Every work edge zone read by either end of a spacer reaches at most the stated six packets.
    n = 16
    code = quartet_code(tuple(range(455*n//8)))
    scopes = [frozenset(c.roots) for c in code.cells]
    neighborhoods = [{j for j, sj in enumerate(scopes) if si & sj} for si in scopes]
    assert all(len(a | b) <= 6 for a, b in product(neighborhoods, repeat=2))
    return generic, 7, n*n


def mini_programs():
    fixed = ({2: 1}, {2: 0})
    # A free shared orientation supplies either 01 or 10 on the two unsigned edges.
    oriented = Cell((0,), (0, 1), (((1,), (2,)), ((1,), (2,))))
    # A private helper emits equal bits at switch zero and opposed bits at switch one.
    private = Cell((), (0, 1), (((0, 3),), ((1, 2),)))
    return (PacketCode(3, fixed, (oriented,)), PacketCode(3, fixed, (private,)))


def literal_controls(rng):
    body, rows, chunks = scattered()
    sums = literal_syndrome_masses(body, rows, chunks)
    local = ParityPath(body, ParityStage(body.stage, {}, 2))
    indexes = (0, 1, 2)
    edges = local.stage.scopes[:3]
    clamped = [ParityStage(body.stage, {edge: (w >> i) & 1 for i, edge in enumerate(edges)}, 2)
               for w in range(8)]
    counts = marks = draws = atoms = 0
    forced = 0
    for code in mini_programs():
        target = PhysicalPacketPath(local, code)
        total = sum(v for w, v in enumerate(sums) if code.decode(w) is not None)
        lo, hi = target.count_interval(F(1, 10))
        assert lo <= total <= hi <= F(11, 10)*lo
        low, high = target.observation_probability(F(1, 12))
        assert low <= F(total, sum(sums)) <= high <= F(13, 12)*low
        counts += 2
        for y in BITS:
            words = list(code.full_words(y))
            part = sum(sums[w] for w in words)
            pl, ph = target.switch_probability(y, F(1, 15))
            assert pl <= F(part, total) <= ph <= F(16, 15)*pl
            counts += 1
            for b in BITS:
                chart = PacketChart(target, b, y, {}, {})
                scalar = {w: clamped[w].reference(b) for w in words}
                assert sum(scalar.values()) == chart.reference
                # Ordinary gas sampling almost never proposes a spacer at this strength.
                v = next(v for v in range(local.stage.base.n, len(local.stage.at))
                         if any(j in code.position for j in local.stage.at[v]))
                for _ in range(4):
                    assert isinstance(chart.thin(frozenset({v}), rng), bool)
                    forced += 1
                for component in (frozenset({1}), frozenset({27}), frozenset({84})):
                    direct = sum(v*clamped[w].activity(b, component) for w, v in scalar.items())/chart.reference
                    assert direct == chart.activity(component)
                    marks += 1
        sample = target.prepare_sampler()
        for _ in range(3):
            bits, colors = sample(rng)
            parents = tuple(bits[v] for v in body.parent_ids)
            work = tuple(tuple(bits[v] for v in record) for record in body.work_ids)
            tau = tuple(bits[v] for v in body.selector_ids)
            word = sum((sum(work[g][0] for g in local.stage.edge_groups[j]) % 2) << j for j in indexes)
            assert code.decode(word) is not None and len(colors) == len(rows)*(body.stage.base.spacer+1)
            assert parents[0] == 1 and parents[2] == 0
            for other in range(8):
                changed = dict(bits)
                for edge in indexes:
                    out = body.work_ids[local.stage.edge_groups[edge][0]][0]
                    changed[out] ^= ((word ^ other) >> edge) & 1
                free = tuple(tuple(changed[v] for v in record) for record in body.work_ids)
                raw = literal_weight(rows, body.stage.base, changed, colors)
                assert local.stage.atom_weight(parents, (tau, free, colors)) == raw
                actual = F(raw, total) if code.decode(other) is not None else 0
                lower, upper = target.atom_probability(parents, (tau, free, colors), F(1, 10))
                assert lower <= actual <= upper <= F(11, 10)*lower
                atoms += 1
            draws += 1
    return counts, marks, draws, atoms, forced


def recognition_rejection():
    edges = [(i, i+1) for i in range(3) for _ in range(24)]
    rows, _, parents = body_fixture(4, edges, None, 1, 1, 9214)
    eq = [([(parents[0], parents[1]), (parents[2], parents[3])], 1)]
    try:
        from_quartet_clauses(rows, 2, 0, eq)
    except ValueError as error:
        assert "integral guarded quartet" in str(error)
    else:
        raise AssertionError("unrelated printed body passed recognition")
    return len(rows)


def main():
    rng = Random(471933)
    print("Registered affine words, reversed edge order and redundant observations:", printed_codes(rng), flush=True)
    print("Exact four-chart masses and pinned conditional submasses:", reference_masses(rng), flush=True)
    print("Reconstructed words on literal permutations and exact reordered chart masses:", reordered_quartets(rng), flush=True)
    print("Original-strength rate, strip inventories and pair neighborhoods:", incidence(), flush=True)
    print("Rejected controls in the named private-row entry point:", recognition_rejection(), flush=True)
    print("Physical mass intervals, marked coefficients, complete draws, atom scores and forced births:",
          literal_controls(rng), flush=True)


if __name__ == "__main__":
    main()
