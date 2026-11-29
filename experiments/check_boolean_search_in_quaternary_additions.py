"""Check actual source costs, register ranks, named fibers and the deterministic passer."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from boolean_search_in_quaternary_additions import (
    BooleanAdditionLift, DIGITS, FIX_BOOLEAN, Packet, SWAP, bounded_occurrence,
    coherent_copies, cycle_split, known_reference,
    local_prices, low_loss_cover, named_packet_word, passing_word, registered_packets,
)
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from equality_sign_queries import rank
from finding_quaternary_packets_in_unlabelled_rows import UnlabelledAdditions
from recovering_quaternary_addition_from_signed_packets import PacketTable, opposite, signed_packet


def old_cost(rows, word):
    return sum(not any(((word >> (abs(x)-1)) & 1) == (x > 0) for x in row) for row in rows)


def arithmetic():
    zero = tuple((i, (i+1) % 8, (i+3) % 8) for i in range(8))
    assert len({tuple(sorted(pair)) for row in zero for pair in combinations(row, 2)}) == 24
    assert [digits for digits in product(DIGITS, repeat=8)
            if all((digits[a]+digits[b]) % 4 == digits[c] for a, b, c in zero)] == [(0,)*8]
    assert [d for d in DIGITS if (d+FIX_BOOLEAN[d]) % 4 == SWAP[d]] == [0, 1, 2]
    assert [d for d in DIGITS if FIX_BOOLEAN[d] == d] == [0, 1]
    regs = ((1, 2), (3, 4), (5, 6))
    rng = Random(518502)
    forms = tuple((0, *p) for p in permutations((1, 2, 3)))
    assignments = native = 0
    for linear in product(forms, repeat=3):
        frames = tuple(tuple(d ^ shift for d in f) for f, shift in zip(linear, rng.choices(DIGITS, k=3)))
        (_, rows), _ = signed_packet(regs, (0, 1, 2), frames, 6)
        packet = Packet((0, 1, 2), frames, rows, 7)
        masks = literal_masks(rows)
        helpers, prices = local_prices(tuple(range(1, 7)), rows)
        reported = Counter()
        for a, b, c in product(DIGITS, repeat=3):
            word = named_packet_word(regs, packet, (a, b, c))
            energy = loss(masks, word)
            distance = (((frames[0][a]+frames[1][b]) % 4) ^ frames[2][c]).bit_count()
            assert energy == distance
            best, h = prices[a+4*b+16*c]
            assert best <= distance and (best == 0) == (distance == 0)
            assert loss(masks, a+4*b+16*c+(h << 6)) == best
            if len(helpers) == 2:
                assert best == distance
            reported[energy] += 1
            assignments += 1
            native += 2*len(rows)
        assert reported == {0: 16, 1: 32, 2: 16}
    return 4**8, assignments, native


def projected_rank(regs, packets):
    incident = [set() for _ in regs]
    equations = []
    for ports, rows in packets:
        table = PacketTable(regs, ports, rows)
        mask = 0
        for v, frame in zip(ports, table.frames):
            incident[v].add(opposite(frame))
            low = ((frame[1] ^ frame[0]) & 1) + 2*((frame[2] ^ frame[0]) & 1)
            mask |= low << (2*v)
        equations.append(mask)
    contested = [v for v, matchings in enumerate(incident) if len(matchings) > 1]
    chosen = sum(3 << (2*v) for v in contested)
    return len(contested), 2*len(contested)-rank(equations)+rank(row & ~chosen for row in equations)


def scrambled(rows, names, rng):
    rename = list(range(1, names+1))
    rng.shuffle(rename)
    rename = [0] + [x if rng.randrange(2) else -x for x in rename]
    replacement = [tuple(rng.sample([rename[abs(x)]*(1 if x > 0 else -1) for x in row], 3))
                   for row in rows]
    rng.shuffle(replacement)
    return replacement


def check_scopes(lift):
    count = Counter(p for packet in lift.packets for p in packet.ports)
    sharing = Counter(tuple(sorted(pair)) for packet in lift.packets for pair in combinations(packet.ports, 2))
    assert max(sharing.values()) == 1 and min(count.values()) > 0
    assert all(len({abs(x) for x in row}) == 3 for row in lift.rows)
    uses = Counter(abs(x) for row in lift.clauses for x in row)
    assert max(count.values()) <= max(2*max(uses.values())+2, 7)
    assert max(Counter(abs(x) for row in lift.rows for x in row).values()) <= 12*max(count.values())
    n, m = len(lift.variables), len(lift.clauses)
    validators = n if lift.fix_high else 0
    assert (len(lift.rows), len(lift.packets), len(lift.registers)) == (
        372*m+52*validators, 23*m+3*validators, n+22*m+2*validators,
    )


def wires_and_fibers():
    rng = Random(1933)
    projected = fillings = scored = edits = witnesses = passes = 0
    for signs in product((-1, 1), repeat=3):
        clauses = (tuple((i+1)*sign for i, sign in enumerate(signs)),)
        for fixed in (True, False):
            lift = BooleanAdditionLift(clauses, fix_high=fixed)
            check_scopes(lift)
            masks = literal_masks(lift.rows)
            for b in range(8):
                for high in range(1 if fixed else 8):
                    word = lift.lift(b, high)
                    assert lift.read(word) == b
                    assert loss(masks, word) == old_cost(clauses, b)
                    fillings += 1
                    scored += len(masks)
            if signs in ((-1, 1, -1), (1, -1, 1)):
                regs, packets = registered_packets(scrambled(lift.rows, lift.names, rng))
                assert projected_rank(regs, packets) == (5+3*fixed, 4+3*fixed)
                projected += 1
    fixtures = [
        ((1, -2, 3),), ((1, 1, 1), (-1, -1, -1)),
        ((1, 1, 1), (-1, 2, 2)), tuple(product(*((i, -i) for i in (1, 2, 3)))),
        tuple((i+1, -i-1, 1+(i+1) % 19) for i in range(19)),
    ]
    results = []
    for rows in fixtures:
        lift = BooleanAdditionLift(rows)
        check_scopes(lift)
        n, m = len(lift.variables), len(rows)
        original = literal_masks(lift.rows)
        sample = scrambled(lift.rows, lift.names, rng)
        regs, packets = registered_packets(sample)
        assert projected_rank(regs, packets) == (5*m+n, 4*m+n)
        projected += 1
        count = None
        if m <= 2:
            network = UnlabelledAdditions(lift.rows)
            good = {lift.lift(b) for b in range(1 << n) if old_cost(rows, b) == 0}
            assert {network.unrank(i) for i in range(network.count)} == good
            assert network.projection_size == 2**(4*m+n)
            count = network.count
            witnesses += len(good)
        if m == 1:
            free = BooleanAdditionLift(rows, fix_high=False)
            net = UnlabelledAdditions(free.rows)
            expected = {free.lift(b, h) for b, h in product(range(8), repeat=2) if old_cost(rows, b) == 0}
            assert {net.unrank(i) for i in range(net.count)} == expected
            witnesses += net.count
        mu = lift.lift(0)
        for j in range(400):
            if j % 25 == 0:
                mu = lift.lift(rng.randrange(1 << n))
            for _ in range(1 + j % 3):
                mu ^= 1 << rng.randrange(lift.names)
            assert loss(original, mu) >= old_cost(rows, lift.read(mu))
            edits += 1
            scored += len(original)
        word, matched = low_loss_cover(regs, packets)
        assert matched > 0
        price = loss(literal_masks(sample), word)
        assert price <= len(packets)-matched and 32*price < 3*len(sample)
        passes += len(sample)
        results.append((m, len(sample), 4*m+n, count, matched, price))
    return projected, fillings, scored, edits, witnesses, passes, results


def split_checks():
    tested = evaluated = largest = 0
    for rows in (((1, 1, 1), (-1, -1, -1)), ((1, 1, 1), (2, 2, 2)),
                 ((1, -2, 3),), ((1, 1, 1),)):
        split, blocks = bounded_occurrence(rows)
        names = sum(map(len, blocks.values()))
        assert names <= 13
        old_names = max(blocks)
        degree = Counter(abs(x) for row in split for x in row)
        assert max(degree.values()) <= 73 and len(split) <= 290*len(rows)
        # Boolean clauses may repeat a literal before the final proper addition lift.
        counts = Counter(split)
        best = len(split)
        for candidate in range(1 << names):
            b = sum((2*sum((candidate >> (x-1)) & 1 for x in group) > len(group)) << (v-1)
                    for v, group in blocks.items())
            cost = sum(mult for row, mult in counts.items() if old_cost((row,), candidate))
            assert cost >= old_cost(rows, b)
            tested += 1
            best = min(best, cost)
        assert best == min(old_cost(rows, x) for x in range(1 << old_names))
        for b in range(1 << old_names):
            word = coherent_copies(b, blocks)
            assert old_cost(split, word) == old_cost(rows, b)
        if len(rows) == 1 and old_names == 1:
            lifted = BooleanAdditionLift(split)
            check_scopes(lifted)
            for b in (0, (1 << names)-1):
                assert loss(literal_masks(lifted.rows), lifted.lift(b)) == old_cost(split, b)
                evaluated += len(lifted.rows)
            largest = len(lifted.rows)
    return tested, evaluated, largest



def reference_sectors():
    old_words = lifted_scores = 0
    sectors = []
    formulas = [((1, -2, 3),), ((1, 1, 1), (-1, -1, -1)),
                tuple(product(*((i, -i) for i in (1, 2, 3))))]
    for formula in formulas:
        rows, switch, known = known_reference(formula)
        split, copies = cycle_split(rows)
        assert max(Counter(abs(x) for row in split for x in row).values()) <= 4
        n = max(abs(x) for row in rows for x in row)
        actual = {w for w in range(1 << n) if old_cost(rows, w) == 0}
        old_words += 1 << n
        ground = {w & ((1 << (switch-1))-1) for w in actual if w & (1 << (switch-1))}
        assert ground == {w for w in range(1 << (switch-1)) if old_cost(formula, w) == 0}
        assert {w for w in actual if not w & (1 << (switch-1))} == {known}
        if len(formula) <= 2:
            lift = BooleanAdditionLift(split)
            check_scopes(lift)
            masks = literal_masks(lift.rows)
            for w in actual:
                clone = coherent_copies(w, copies)
                assert old_cost(split, clone) == 0
                assert loss(masks, lift.lift(clone)) == 0
                lifted_scores += len(lift.rows)
        sectors.append((len(actual), len(ground)))
    for f in (((1, 1, 1), (-1, -1, -1)), ((1, -1, 2),)):
        rows, copies = cycle_split(f)
        witnesses = {w for w in range(1 << (3*len(f))) if old_cost(rows, w) == 0}
        assert witnesses == {coherent_copies(x, copies) for x in range(1 << max(copies)) if not old_cost(f, x)}
    return old_words, lifted_scores, sectors


def three_shores():
    q = 3
    regs = tuple((2*i+1, 2*i+2) for i in range(3*q))
    rng = Random(7900)
    tables, flat, offsets = [], [], []
    last = 6*q
    for j, x in product(range(q), repeat=2):
        v = x, q+(x+j) % q, 2*q+(x+2*j) % q
        shift = int((j, x) == (0, 0)) ^ (2*rng.randrange(2))
        (_, packet), last = signed_packet(regs, v, (DIGITS, DIGITS, tuple(d ^ shift for d in DIGITS)), last)
        _, prices = local_prices(tuple(n for port in v for n in regs[port]), packet)
        tables.append((v, tuple(e for e, _ in prices)))
        flat.extend(packet)
        offsets.append((v, shift))
    hist = Counter()
    for digits in product(DIGITS, repeat=3*q):
        native = sum(p[digits[a]+4*digits[b]+16*digits[c]] for (a, b, c), p in tables)
        compare = sum((((digits[a]+digits[b]) % 4) ^ digits[c] ^ s).bit_count() for (a, b, c), s in offsets)
        assert native == compare
        hist[native] += 1
    assert min(hist) > 0 and sum(e*n for e, n in hist.items()) == 9*4**9
    sample = scrambled(flat, last, rng)
    assert loss(literal_masks(sample), passing_word(sample)) <= 8
    assert loss(literal_masks(flat), passing_word(flat)) <= 8
    assert Fraction(3, 32*108504) == Fraction(1, 1157376)
    return sum(hist.values()), min(hist), hist[min(hist)], max(hist)


if __name__ == "__main__":
    print("Zero tile, honest local assignments and literal row scores", arithmetic(), flush=True)
    print("Unlabelled ranks, lifts, row scores, defect words, witnesses, passing rows, fixtures", wires_and_fibers(), flush=True)
    print("Clone words, composed row evaluations and largest split print", split_checks(), flush=True)
    print("Reference words, named lifted scores and (total, search) sectors", reference_sectors(), flush=True)
    print("Independent three-shore core words, minimum, degeneracy, maximum", three_shores(), flush=True)
