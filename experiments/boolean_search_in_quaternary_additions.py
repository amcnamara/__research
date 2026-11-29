"""Encode Boolean clauses in signed addition packets and find a low-loss named word."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product
from math import isqrt

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from finding_quaternary_packets_in_unlabelled_rows import SignedScopes, choose_bridges, recover_groups
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet
from sampler_local_views import mgg_edges


SWAP = (0, 2, 1, 3)
BAD_POSITIVE = tuple(d ^ 1 for d in SWAP)
FIX_BOOLEAN = (0, 1, 3, 2)


@dataclass(frozen=True)
class Packet:
    ports: tuple
    frames: tuple
    rows: tuple
    first_private: int


def named_packet_word(registers, packet, digits):
    """Satisfy all alias, carry and input-parity gates for arbitrary port digits."""
    raw = private = 0
    site = packet.first_private
    values = []
    for port, frame in zip(packet.ports, packet.frames):
        digit = digits[port]
        encoded = frame[digit]
        values.append(encoded)
        for bit, name in enumerate(registers[port]):
            raw |= ((digit >> bit) & 1) << (name - 1)
            if ((frame[0] ^ frame[1]) & (frame[0] ^ frame[2])) >> bit & 1:
                private |= ((encoded >> bit) & 1) << (site - 1)
                site += 1
    first, second, _ = values
    private |= (((first ^ second) >> 1) & 1) << (site - 1)
    private |= (first & second & 1) << site
    return raw | private


class BooleanAdditionLift:
    """The low bit of each declared Boolean register decodes a source variable."""

    def __init__(self, clauses, *, fix_high=True):
        self.clauses = tuple(tuple(row) for row in clauses)
        if not self.clauses or any(len(row) != 3 or any(type(x) is not int or x == 0 for x in row)
                                   for row in self.clauses):
            raise ValueError("a nonempty list of three signed literals per clause is required")
        self.variables = sorted({abs(x) for row in self.clauses for x in row})
        self.boolean = {v: i for i, v in enumerate(self.variables)}
        self.fix_high = fix_high
        specs = []
        self.cells = []
        self.validators = {}
        count = len(self.boolean)

        def fresh(n):
            nonlocal count
            first = count
            count += n
            return tuple(range(first, count))

        def add(a, b, c, left=DIGITS, right=DIGITS, out=DIGITS):
            specs.append(((a, b, c), (left, right, out)))

        first_cell = {}
        for row in self.clauses:
            zeros = fresh(8)
            for i, z in enumerate(zeros):
                add(z, zeros[(i+1) % 8], zeros[(i+3) % 8])
            wires = []
            for j, lit in enumerate(row):
                v = self.boolean[abs(lit)]
                first_cell.setdefault(v, zeros)
                w, u, d = fresh(3)
                add(v, zeros[j], w)
                add(w, zeros[3], u)
                add(v, u, d)
                wires.append((w, u, d))
            flags = [BAD_POSITIVE if lit > 0 else SWAP for lit in row]
            s, t, y, r, h = fresh(5)
            add(wires[0][2], wires[1][2], s, flags[0], flags[1])
            add(s, wires[2][2], t, right=flags[2])
            add(y, zeros[4], t)
            add(y, zeros[5], r)
            add(y, zeros[6], h)
            add(t, r, h, right=FIX_BOOLEAN, out=SWAP)
            self.cells.append((zeros, wires, (s, t, y, r, h)))
        if fix_high:
            for v, zeros in sorted(first_cell.items()):
                i, j = fresh(2)
                add(v, zeros[5], i)
                add(i, zeros[6], j)
                add(j, zeros[7], v, out=FIX_BOOLEAN)
                self.validators[v] = (i, j)
        self.registers = tuple((2*i+1, 2*i+2) for i in range(count))
        self.packets = []
        last = 2*count
        for ports, frames in specs:
            start = last+1
            (_, rows), last = signed_packet(self.registers, ports, frames, last)
            self.packets.append(Packet(ports, frames, rows, start))
        self.names = last
        self.rows = tuple(row for packet in self.packets for row in packet.rows)

    def lift(self, bits, high=0):
        """Bit i in bits and high belongs to the ith sorted source variable."""
        n = len(self.boolean)
        if not (0 <= bits < 1 << n and 0 <= high < 1 << n) or (self.fix_high and high):
            raise ValueError("input bit word or free high coordinates outside the declared fiber")
        digits = [0]*len(self.registers)
        for v in self.boolean.values():
            digits[v] = ((bits >> v) & 1) + 2*((high >> v) & 1)
        for row, (_, wires, tail) in zip(self.clauses, self.cells):
            flags = []
            for lit, (w, u, d) in zip(row, wires):
                v = self.boolean[abs(lit)]
                digits[w] = digits[u] = digits[v]
                digits[d] = 2*digits[v] % 4
                flags.append((BAD_POSITIVE if lit > 0 else SWAP)[digits[d]])
            s, t, y, r, h = tail
            digits[s] = flags[0] + flags[1]
            digits[t] = digits[y] = digits[r] = digits[h] = digits[s] + flags[2]
        for v, (i, j) in self.validators.items():
            digits[i] = digits[j] = digits[v]
        word = 0
        for packet in self.packets:
            word |= named_packet_word(self.registers, packet, digits)
        return word

    def read(self, word):
        return sum(((word >> (self.registers[v][0]-1)) & 1) << v for v in self.boolean.values())


def registered_packets(rows):
    """Recover a packet cover without branching on the projected parity rank."""
    source = SignedScopes(rows)
    matching, choices = source.bridge_components()
    index, _ = choose_bridges(source, matching, choices)
    for i, alternatives in enumerate(choices):
        matching.update(alternatives[(index >> i) & 1])
    regs, packets, _ = recover_groups(source, matching, 0)
    return regs, packets


def local_prices(raw, rows):
    """Exact local loss and a minimizing private word at each of the 64 port words."""
    helpers = sorted({abs(v) for row in rows for v in row} - set(raw))
    if len(helpers) > 5:
        raise ValueError("more than five private sites in an addition packet")
    idx = {v: i+1 for i, v in enumerate((*raw, *helpers))}
    masks = literal_masks(tuple(idx[abs(v)] if v > 0 else -idx[-v] for v in row) for row in rows)
    prices = tuple(min((loss(masks, w | (h << 6)), h) for h in range(1 << len(helpers)))
                   for w in range(64))
    return helpers, prices


def low_loss_cover(registers, packets):
    """Expose disjoint uniform Latin triples and derandomize the other packet prices."""
    incident = defaultdict(list)
    tables = []
    scopes = Counter(frozenset(ports) for ports, _ in packets)
    groups = []
    selected, matched = set(), set()
    for i, (ports, clauses) in enumerate(packets):
        raw = tuple(v for p in ports for v in registers[p])
        helpers, prices = local_prices(raw, clauses)
        if sum(cost for cost, _ in prices) > 64:
            raise ValueError("a recovered packet exceeds the promised mean loss")
        tables.append((ports, helpers, prices))
        for port in ports:
            incident[port].append(i)
        if scopes[frozenset(ports)] == 1 and matched.isdisjoint(ports):
            states = [(a, b, c) for a, b, c in product(DIGITS, repeat=3)
                      if prices[a + 4*b + 16*c][0] == 0]
            if len(states) != 16 or any(len({(x[j], x[k]) for x in states}) != 16
                                        for j, k in ((0, 1), (0, 2), (1, 2))):
                raise ValueError("the selected packet needs a Latin relation")
            groups.append((ports, states))
            selected.add(i)
            matched.update(ports)
    groups.extend(((v,), [(d,) for d in DIGITS]) for v in range(len(registers)) if v not in matched)
    fixed = {}
    for group, states in groups:
        scores = [0]*len(states)
        affected = {i for v in group for i in incident[v]} - selected
        for i in affected:
            ports, _, prices = tables[i]
            touched = [j for j, v in enumerate(ports) if v in group]
            slots = [group.index(ports[j]) for j in touched]
            unknown = sum(v not in fixed and v not in group for v in ports)
            # Each other unexposed Latin triple supplies at most two independent digits.
            factor = 64 // (4**unknown)
            sums = Counter()
            for values in product(*(DIGITS if v not in fixed else (fixed[v],) for v in ports)):
                a, b, c = values
                sums[tuple(values[j] for j in touched)] += factor*prices[a+4*b+16*c][0]
            for j, state in enumerate(states):
                scores[j] += sums[tuple(state[k] for k in slots)]
        state = states[min(range(len(states)), key=scores.__getitem__)]
        fixed.update(zip(group, state))
    word = sum(((fixed[v] >> j) & 1) << (name-1)
               for v, names in enumerate(registers) for j, name in enumerate(names))
    for ports, helpers, prices in tables:
        raw = sum(fixed[p] << (2*j) for j, p in enumerate(ports))
        _, h = prices[raw]
        word |= sum(((h >> j) & 1) << (name-1) for j, name in enumerate(helpers))
    return word, len(selected)


def passing_word(rows):
    """Return an actual named word of loss at most one per unselected packet."""
    registers, packets = registered_packets(rows)
    return low_loss_cover(registers, packets)[0]


def bounded_occurrence(clauses):
    """Connect components, split on square expanders and preserve absolute minimum loss."""
    rows = list(map(tuple, clauses))
    if not rows or any(len(row) != 3 or 0 in row for row in rows):
        raise ValueError("nonempty Boolean triple input required")
    parent = {abs(x): abs(x) for row in rows for x in row}

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for row in rows:
        a, b, c = map(abs, row)
        parent[root(b)] = root(a)
        parent[root(c)] = root(a)
    roots = sorted({root(v) for v in parent})
    rows.extend((a, -a, b) for a, b in zip(roots, roots[1:]))
    occurrences = defaultdict(list)
    for i, row in enumerate(rows):
        for j, lit in enumerate(row):
            occurrences[abs(lit)].append((i, j))
    split = [[0]*3 for _ in rows]
    links = []
    last = 0
    blocks = {}
    for v, spots in sorted(occurrences.items()):
        side = isqrt(len(spots)-1)+1
        names = tuple(range(last+1, last+side*side+1))
        last += side*side
        blocks[v] = names
        for name, (i, j) in zip(names, spots):
            split[i][j] = name if rows[i][j] > 0 else -name
        for a, b in mgg_edges(side):
            x, y = names[a], names[b]
            links.extend(((-x, -x, y), (x, -y, -y))*3)
    return tuple(map(tuple, split)) + tuple(links), blocks


def known_reference(clauses):
    """A switch-zero witness and one switch-one witness for each original solution."""
    clauses = tuple(map(tuple, clauses))
    if not clauses or any(len(row) != 3 or 0 in row for row in clauses):
        raise ValueError("a nonempty Boolean triple input is required")
    variables = sorted({abs(x) for row in clauses for x in row})
    switch = max(variables)+1
    rows = [(switch, -x, -x) for x in variables]
    reference = 0
    for i, (a, b, c) in enumerate(clauses, start=1):
        t = switch+i
        rows.extend(((-b, t, t), (-c, t, t), (b, c, -t), (-switch, a, t)))
        if b < 0 or c < 0:
            reference |= 1 << (t-1)
    return tuple(rows), switch, reference


def cycle_split(clauses):
    """Give each literal a fresh clone. A directed implication cycle forces agreement."""
    clauses = tuple(map(tuple, clauses))
    if not clauses or any(len(row) != 3 or 0 in row for row in clauses):
        raise ValueError("a nonempty Boolean triple input is required")
    copies = defaultdict(list)
    rows = []
    for i, row in enumerate(clauses):
        new = []
        for j, lit in enumerate(row):
            name = 3*i+j+1
            copies[abs(lit)].append(name)
            new.append(name if lit > 0 else -name)
        rows.append(tuple(new))
    for group in copies.values():
        if len(group) > 1:
            rows.extend((-a, -a, b) for a, b in zip(group, group[1:]+group[:1]))
    return tuple(rows), dict(copies)


def coherent_copies(word, blocks):
    return sum(((word >> (v-1)) & 1) << (x-1) for v, names in blocks.items() for x in names)
