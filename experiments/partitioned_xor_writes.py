"""Joint conditional edge tests for partitioned writes on the 24-copy XOR path."""

from collections import deque
from fractions import Fraction
from itertools import product
from math import isqrt, prod

from clamped_raw_word_gap import gate_violations
from interior_selector_marginal import IDENTITY, bridge, mul, power, private, trace_chain
from joined_pairwise_source import buffer_checks, grow
from three_rates_in_a_physical_xor_block import BITS, ROWS, gate_controls


def packet_checks():
    count = 0
    for q in (3, 7, 11):
        t = Fraction(1, q)
        r = 2*t/(1+t*t)
        for parent, selectors, pin, output in product(ROWS, product(BITS, repeat=4), BITS, BITS):
            value = t**((1-pin)*output)
            for row, selector in zip(ROWS, selectors):
                literals = (int(output == (row[0] ^ row[1])),
                            int(parent[0] != row[0]), int(parent[1] != row[1]))
                value *= sum(t**gate_violations(selector, literals, gate) for gate in BITS)
            odd = parent[0] ^ parent[1]
            predicted = (1+t)**3*(1+t*t)*t**((1-pin)*output)
            predicted *= r**(selectors[ROWS.index(parent)]*(output != odd))
            assert value == predicted
            count += 1
    return count


def neighbors(vertex, side):
    x, y = divmod(vertex, side)
    shifts = ((x+2*y, y), (x-2*y, y), (x+2*y+1, y), (x-2*y-1, y),
              (x, y+2*x), (x, y-2*x), (x, y+2*x+1), (x, y-2*x-1))
    return sorted({(a % side)*side + b % side for a, b in shifts} - {vertex})


def patch(side, root, radius):
    tree = [(root, -1)]
    visited = {root}
    queue = deque([root])
    while len(tree) < 120:
        vertex = queue.popleft()
        for neighbor in neighbors(vertex, side):
            if neighbor in visited:
                continue
            visited.add(neighbor)
            tree.append((neighbor, vertex))
            queue.append(neighbor)
            if len(tree) == 120:
                break
    interior = set(visited)
    for _ in range(radius):
        interior.update({u for v in interior for u in neighbors(v, side)})
    shell = {u for v in interior for u in neighbors(v, side)} - interior
    return tree, interior, shell


def layout_checks():
    # Large canonical squares can be checked locally without storing the whole graph.
    blocks = 10**9
    side = isqrt(121*blocks)+1
    assert (side-1)**2 < 121*blocks+1 <= side**2
    reserved = set()
    filler = donors = trees = 0
    example = None
    for index in range(1, 61):
        root = (1009*index % side)*side + (1013*index % side)
        tree, interior, shell = patch(side, root, 2)
        if (interior | shell) & reserved:
            continue
        reserved.update(interior | shell)
        pins = [u for u, _ in tree[:24]]
        roles = [u for u, _ in tree]
        assert len(set(roles)) == 24+4*24
        assert all(parent in pins and parent in neighbors(u, side) for u, parent in tree[1:24])
        assert all(set(neighbors(u, side)) <= interior | shell for u in interior)
        filler += len(interior)-120
        # For this resource fixture choose a=4, J=3, L=9, with the proof's upper count.
        donors += 3*(4*(7+16*3)*len(interior)+1)
        example = [-1] + [pins.index(parent) for _, parent in tree[1:24]]
        trees += 1
        if trees == 4:
            break
    assert trees == 4 and donors+filler+2*trees < blocks+1
    return trees, len(reserved), donors, example


def wired_weight(parents, q, coupling, record, observed):
    # The example pin tree has an additional native edge from each pin to its
    # matching guard selector. Integrate that selector and the odd output first.
    size = len(parents)
    pending = [[1, 1] for _ in parents]
    for i in reversed(range(size)):
        for pin in BITS:
            site = 0
            for guard, output in product(BITS, repeat=2):
                if i in observed and observed[i] != output:
                    continue
                # External observations contribute different positive unary fields.
                field = (2+(i+record+3*pin) % 5)*(1+(2*i+record+2*guard) % 4)
                pin_factor = 1 if output and not pin else q
                gate_factor = 2*q if guard and not output else q*q+1
                site += field*q**(coupling*(guard == pin))*pin_factor*gate_factor
            pending[i][pin] *= site
        parent = parents[i]
        if parent >= 0:
            for exterior in BITS:
                pending[parent][exterior] *= sum(
                    q**(coupling*(pin == exterior))*pending[i][pin] for pin in BITS)
    return sum(pending[0])


def wired_checks(tree):
    cases = 0
    for q, coupling, record in product((3, 7, 11), (1, 2), range(5)):
        total = wired_weight(tree, q, coupling, record, {})
        for child in range(1, len(tree)):
            parent = tree[child]
            table = [wired_weight(tree, q, coupling, record, {parent: x, child: y}) for x, y in ROWS]
            assert sum(table) == total and table[0]*table[3] > table[1]*table[2]
            cases += 1
    return cases


def cut_checks():
    # Restricted-growth words enumerate every set partition with no labelling duplicates.
    tree = (-1, 0, 0, 2, 3, 1, 4, 2)
    def partitions(labels):
        if len(labels) == len(tree):
            yield labels
            return
        for label in range(max(labels)+2):
            yield from partitions(labels+(label,))
    count = 0
    for labels in partitions((0,)):
        if max(labels) == 0:
            continue
        assert any(labels[i] != labels[tree[i]] for i in range(1, len(tree)))
        count += 1
    assert count == 4139
    return count


def add_matrices(options):
    return [[sum(m[i][j] for m in options) for j in range(3)] for i in range(3)]


def literal_block_transfers(spacer, parent):
    # Three free pin selectors, a path of native equalities, four clamped clause
    # selectors per output, all their free gates and the three free pin rewards.
    # Each row has two repetitions. Each individual letter gets a true donor edge.
    letters = [mul(private(bit), bridge(spacer)) for bit in BITS]
    unit = [power(mul(letter, letters[1]), 2) for letter in letters]
    terms = {}
    for output, pin in ROWS:
        packet = mul(unit[int(bool(pin or not output))], add_matrices([unit[1], unit[pin]]))
        for row in ROWS:
            options = []
            for gate in BITS:
                local = IDENTITY
                for control in gate_controls(parent, output, row, gate):
                    local = mul(local, unit[control])
                options.append(local)
            packet = mul(packet, add_matrices(options))
        terms[output, pin] = packet
    equality = {(x, y): mul(unit[int(x <= y)], unit[int(y <= x)]) for x, y in ROWS}
    transfers = {}
    for outputs in product(BITS, repeat=3):
        options = []
        for pins in product(BITS, repeat=3):
            factors = [terms[o, t] for o, t in zip(outputs, pins)]
            factors.extend(equality[x, y] for x, y in zip(pins, pins[1:]))
            body = IDENTITY
            for factor in factors:
                body = mul(body, factor)
            options.append(body)
        transfers[outputs] = add_matrices(options)
    return transfers


def literal_ring(spacer, parent):
    probe = mul(private(1, probe=True), bridge(spacer, demand=1))
    weights = {word: trace_chain([body, probe])
               for word, body in literal_block_transfers(spacer, parent).items()}
    covariances = []
    for i in range(2):
        table = [sum(w for word, w in weights.items() if word[i:i+2] == pair) for pair in ROWS]
        value = Fraction(table[0]*table[3]-table[1]*table[2], sum(table)**2)
        assert value > 0
        covariances.append(value)
    return covariances


def replica_checks():
    # Six distinct tested hosts on a nine-selector path. Site 7 is a free
    # shell site. The exterior has a nonattractive boundary interaction,
    # one past output, one future bit, and 23 further fixed selector values.
    q = 5
    path = [((1 << (i+1)) | ((1 << i) >> 1)) & 511 for i in range(9)]
    seed = sum(1 << i for i in range(1, 7))
    interior = seed | 1 << 7
    outputs = tuple(product(BITS, repeat=3))

    def local(mask):
        spins = tuple(1-((mask >> i) & 1) for i in range(9))
        base = q**(2*sum(left == right for left, right in zip(spins, spins[1:])))
        base *= prod(2*q if t else q+1 for t in spins[1:8])
        rows = []
        for word in outputs:
            weight = base
            for o, pin, guard in zip(word, (2, 3, 4), (1, 5, 6)):
                weight *= 1 if o and not spins[pin] else q
                weight *= 2*q if spins[guard] and not o else q*q+1
            rows.append(weight)
        return rows

    patch_rows = [local(mask) for mask in range(512)]
    wired = {mask: row for mask, row in enumerate(patch_rows) if not (mask & ~interior)}
    reference = [sum(row[i] for row in wired.values()) for i in range(8)]
    combined = {(first, second): grow(seed, seed | first | second, path)
                for first in range(512) for second in wired}
    swaps = marginals = 0
    for past in BITS:
        actual = [[0]*8 for _ in BITS]
        bad = [0, 0]
        all_mass = [0, 0]
        for future in BITS:
            remote_zeros = 1+5*future+past
            physical = {}
            for mask, row in enumerate(patch_rows):
                if mask.bit_count()+remote_zeros >= 16:
                    continue
                left, right = mask & 1, (mask >> 8) & 1
                outer = (11 if left != right else 1)*(1+3*past*left+future+4*future*right)
                physical[mask] = [outer*w for w in row]
            for first, row in physical.items():
                for i, weight in enumerate(row):
                    actual[future][i] += weight
                for second, other in wired.items():
                    component = combined[first, second]
                    mass = sum(row)*sum(other)
                    all_mass[future] += mass
                    if component & ~interior or (first & ~interior).bit_count()+remote_zeros >= 8:
                        bad[future] += mass
                        continue
                    change = (first ^ second) & component
                    first_new, second_new = first ^ change, second ^ change
                    assert combined[first_new, second_new] == component
                    moved, moved_other = physical[first_new], wired[second_new]
                    # Two positive column/row comparisons imply the full 8-by-8 equality.
                    assert all(row[x]*other[0] == moved[0]*moved_other[x] and
                               row[0]*other[x] == moved[x]*moved_other[0] for x in range(8))
                    swaps += 64
        for keep in ((0,), (1,), (0, 1)):
            joint = [sum(actual[f][i] for f in keep) for i in range(8)]
            assert sum(joint)*sum(reference) == sum(all_mass[f] for f in keep)
            distance = sum(abs(a*sum(reference)-r*sum(joint)) for a, r in zip(joint, reference))
            assert distance <= 2*sum(bad[f] for f in keep)
            for i in range(2):
                table = [sum(w for o, w in zip(outputs, joint) if o[i:i+2] == pair) for pair in ROWS]
                assert table[0]*table[3] > table[1]*table[2]
                marginals += 1
    return swaps, marginals


def gate_chain_checks():
    # Independent comparison of the grouped two-tail formula with literal four-row sums.
    count = 0
    for t, excess, parent in product((Fraction(1, 4), Fraction(2, 9)),
                                    (Fraction(1, 7), Fraction(2, 5)), ROWS):
        u = t/(1+t)
        literal = []
        hidden = []
        for outputs in product(BITS, repeat=3):
            value = 1
            for row in ROWS:
                summed = 0
                for gates in product(BITS, repeat=3):
                    controls = [gate_controls(parent, output, row, gate) for output, gate in zip(outputs, gates)]
                    both_false = sum(not cs[-1] and not ds[-1] for cs, ds in zip(controls, controls[1:]))
                    summed += t**sum(cs.count(0) for cs in controls)*(1+excess)**both_false
                value *= summed
            literal.append(value)
            errors = [o ^ parent[0] ^ parent[1] for o in outputs]
            mixture = 0
            for gates in product(BITS, repeat=3):
                weight = prod(u if gate else 1-u for gate in gates)
                weight *= (1+excess)**sum(g*h for g, h in zip(gates, gates[1:]))
                mixture += weight*prod(u if error != gate else 1-u for error, gate in zip(errors, gates))
            hidden.append(mixture)
        assert [x/sum(literal) for x in literal] == [x/sum(hidden) for x in hidden]
        count += len(hidden)
    return count


if __name__ == "__main__":
    print(f"Checked {packet_checks():,} literal XOR packet weights and {buffer_checks():,} buffered ternary traces.")
    trees, sites, donors, pin_tree = layout_checks()
    print(f"Placed {trees} disjoint 120-role patches spanning {sites:,} reserved selector sites with {donors:,} parent donors.")
    print(f"Verified {wired_checks(pin_tree):,} simultaneous adjacent covariances and {cut_checks():,} proper tree partitions.")
    for spacer in (1, 2):
        scores = [v for parent in ROWS for v in literal_ring(spacer, parent)]
        print(f"K={spacer}: {len(scores)} literal three-write determinants range from {float(min(scores)):.7g} to {float(max(scores)):.7g}.")
    swaps, prefix_pairs = replica_checks()
    print(f"Verified {swaps:,} weighted three-output exchanges and {prefix_pairs} edge tables with earlier pins and a fixed or free future.")
    print(f"Compared {gate_chain_checks()} private marked-chain output weights with their binary hidden representation.")
