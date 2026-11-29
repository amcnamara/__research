"""Literal fibers and independent strip counts for ordered component elimination."""

from collections import Counter
from itertools import permutations, product
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from ordered_component_sums_for_closed_additions import OrderedComponentSums
from recovering_quaternary_addition_from_signed_packets import DIGITS, opposite, signed_packet
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw
from single_order_quaternary_witnesses import DirectPacket


SWAP = (0, 2, 1, 3)


def local_fills(rows, raw):
    """Keep the literal satisfying word for each triple of register digits."""
    private = sorted({abs(x) for row in rows for x in row} - set(raw))
    names = (*raw, *private)
    addr = {x: j+1 for j, x in enumerate(names)}
    masks = literal_masks(tuple(addr[abs(x)] if x > 0 else -addr[-x] for x in row)
                          for row in rows)
    fills = {}
    for word in range(1 << len(names)):
        if not loss(masks, word):
            digits = tuple((word >> (2*i)) & 3 for i in range(3))
            assert digits not in fills
            fills[digits] = sum(((word >> i) & 1) << (v-1) for i, v in enumerate(names))
    assert len(fills) == 16
    return fills


def small_fibers():
    rng = Random(62401)
    frames = list(permutations(DIGITS))
    edges = [(u, (u+1) % 4) for u in range(4)] + [(0, 2), (1, 3)]
    regs = [(2*i+1, 2*i+2) for i in range(6)]
    atoms = orders = impossible = direct_words = draws = 0
    padding_values = set()
    for test in range(15):
        crossed = {i for i in range(6) if test >= 2 and ((test+i) % 3 or test == 2)}
        maps = {}
        for e, (u, v) in enumerate(edges):
            if test < 2:
                left = right = DIGITS
            else:
                left = rng.choice(frames)
                right = rng.choice([f for f in frames if
                                    (opposite(f) != opposite(left)) == (e in crossed)])
            maps[u, e], maps[v, e] = left, right
        groups = []
        rows = []
        last = 12
        for v in range(4):
            ports = ((v-1) % 4, 4+v % 2, v)
            local = [maps[v, e] for e in ports]
            if test == 1 and v == 0:
                # The four equations sum to twice the two chord digits plus one.
                local[1] = (1, 2, 3, 0)
            (_, part), last = signed_packet(regs, ports, local, last)
            groups.append((ports, local_fills(part, [x for e in ports for x in regs[e]])))
            rows.extend(tuple(rng.sample(row, 3)) for row in part)
        rng.shuffle(rows)
        law = ClosedQuaternaryLaw(rows, names=last+2)
        masks = literal_masks(rows)
        expected = set()
        for word in product(DIGITS, repeat=len(regs)):
            direct_words += 1
            named = 0
            for ports, fill in groups:
                key = tuple(word[e] for e in ports)
                if key not in fill:
                    break
                named |= fill[key]
            else:
                assert not loss(masks, named) and named not in expected
                expected.add(named)
        if test < 2:
            assert len(expected) == (32 if test == 0 else 0)
        impossible += not expected
        comp = list(range(len(law.roots)))
        for order in permutations(comp):
            engine = OrderedComponentSums(law, order)
            assert engine.count() == len(expected)
            observed = {law.named_word(engine.unrank(i)) for i in range(engine.count())}
            assert observed == expected
            atoms += len(observed)
            orders += 1
            if expected:
                for _ in range(3):
                    draw = engine.draw(rng)
                    assert (draw & ((1 << last)-1)) in expected and not loss(masks, draw)
                    assert draw < 1 << (last+2)
                    padding_values.add(draw >> last)
                    draws += 1
            else:
                try:
                    engine.draw_digits(rng)
                except ValueError:
                    pass
                else:
                    raise AssertionError("empty register fiber returned a draw")
    assert impossible > 0 and padding_values == set(DIGITS)
    return direct_words, atoms, orders, impossible, draws


def strip_source(cells, lanes, loops, cyclic):
    """Each aligned packet ring carries one incident register per packet."""
    slots = [[] for _ in range(cells)]
    channels = cells if cyclic else cells-1
    for c in range(channels):
        for j in range(lanes):
            key = (c, j)
            slots[c].append((key, False))
            slots[(c+1) % cells].append((key, True))
    for c in range(cells):
        # Corresponding ends of the loop chords lie at least 'loops' slots apart.
        slots[c].extend(((cells+c, j), side) for side in (False, True) for j in range(loops))
    packets = sum(map(len, slots))
    cross_keys = sorted({key for cell in slots for key, _ in cell})
    ext = {key: packets+i for i, key in enumerate(cross_keys)}
    registers = packets+len(cross_keys)
    rows, cell_of_ring, shifts = [], [], []
    for c, local in enumerate(slots):
        start = len(cell_of_ring)
        cell_of_ring.extend([c]*len(local))
        shifts.append(2*int(c % 3 == 1))
        for j, (key, swap) in enumerate(local):
            ports = (start+(j-1) % len(local), ext[key], start+j)
            packet = DirectPacket(ports, (False, swap, False))
            part = packet.rows(registers, start+j)
            if j == 0 and shifts[-1]:
                high = 2*(start+j)+2
                part = [tuple(-x if abs(x) == high else x for x in row) for row in part]
            rows.extend(part)
    return rows, cell_of_ring, shifts


def strip_count(lanes, loops, cyclic, shifts):
    # Digits on a bundle independently add d at the first and swap(d) at the
    # second endpoint. On a loop both contributions go to the same ring.
    bundle = {(0, 0): 1}
    for _ in range(lanes):
        nxt = Counter()
        for (a, b), count in bundle.items():
            for d in DIGITS:
                nxt[(a+d) % 4, (b+SWAP[d]) % 4] += count
        bundle = nxt
    loop = {0: 1}
    for _ in range(loops):
        nxt = Counter()
        for a, count in loop.items():
            for d in DIGITS:
                nxt[(a+d+SWAP[d]) % 4] += count
        loop = nxt
    total = 0
    for start in DIGITS if cyclic else (0,):
        current = {start: 1}
        for c, shift in enumerate(shifts):
            outgoing = bundle if cyclic or c+1 < len(shifts) else {(0, 0): 1}
            nxt = Counter()
            for incoming, mass in current.items():
                for (a, b), ways in outgoing.items():
                    # Choose any of four initial ring digits, propagate the rest,
                    # and require closure after the final packet.
                    nxt[b] += 4*mass*ways*loop[(-incoming-a-shift) % 4]
            current = nxt
        total += current[start]
    return total


def growing_strips():
    rng = Random(51933)
    results = []
    for cells, lanes, loops, cyclic, correction in (
            (4, 3, 3, False, -(1 << 24)), (5, 4, 3, True, 0),
            (16, 7, 5, False, -(1 << 200)), (24, 11, 5, True, 1 << 408)):
        rows, ring, shifts = strip_source(cells, lanes, loops, cyclic)
        rng.shuffle(rows)
        law = ClosedQuaternaryLaw(rows)
        quotient = {}
        for v, table in enumerate(law.tables):
            named_regs = [(min(law.registers[e])-1)//2 for e in table.ports]
            labels = {ring[e] for e in named_regs if e < len(ring)}
            assert len(labels) == 1
            c = labels.pop()
            assert quotient.setdefault(c, law.owner[v]) == law.owner[v]
        order = [quotient[c] for c in range(cells)]
        assert len(set(order)) == len(law.roots) == cells
        assert len(law.crossed) == (cells if cyclic else cells-1)*lanes+cells*loops
        pairs = Counter()
        for e in law.crossed:
            (u, _), (v, _) = law.graph.uses[e]
            pairs[tuple(sorted((law.owner[u], law.owner[v])))] += 1
        assert all(pairs[c,c] == loops for c in order)
        assert all(pairs[tuple(sorted((order[c], order[(c+1) % cells])))] == lanes
                   for c in range(cells if cyclic else cells-1))
        expected = strip_count(lanes, loops, cyclic, shifts)
        assert expected == (1 << len(ring)) + correction
        masks = literal_masks(rows)
        for direction in (order, order[::-1]):
            engine = OrderedComponentSums(law, direction)
            assert engine.count() == expected > 0 and engine.width == 1+int(cyclic)
            assert engine.max_states <= 4**(engine.width+1)
            for index in (0, expected//2, expected-1, rng.randrange(expected)):
                named = law.named_word(engine.unrank(index))
                assert not loss(masks, named)
            assert not loss(masks, engine.draw(rng))
        results.append((cells, lanes, loops, len(rows), expected.bit_length(),
                        engine.width, engine.max_states))
    return results


if __name__ == "__main__":
    print("brute register words, unranked literal atoms, orders, empty fibers, draws",
          small_fibers(), flush=True)
    print("cells, parallel edges, loops, rows, count bits, frontier width, peak states",
          growing_strips(), flush=True)
