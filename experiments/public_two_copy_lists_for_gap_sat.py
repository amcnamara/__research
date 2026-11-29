"""Encode Boolean assignments or graph colors as nonzero kernels on four input bits.

An emitted proper formula has five occurrences of every site and a public
width-three right proof on two copies. Names and row order are part of the
canonical encoding. Returned raw words can be scored without the encoder.
"""

from collections import defaultdict
from itertools import combinations

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import forbid
from check_three_right_labels_on_two_copies_of_an_unsatisfiable_formula import (
    EVEN, GUARD, NONZERO, ZERO, answer_to_types, site,
)

MIDDLE = (0, 2)
LAST = (0, 2, 4, 6)


def cell_template(colors):
    for a in range(1, 16):
        low = a & -a
        if a != low:
            for i in range(3):
                triple = (site(i, a), site(i, low), site(i, a ^ low))
                for bad in (1, 2, 4, 7):
                    yield forbid(triple, bad), EVEN
    for a in range(1, 16):
        if a not in colors:
            yield tuple(site(i, a) for i in range(3)), NONZERO


def chain_rows(literals, helpers):
    yield (literals[0], literals[1], helpers[0]), NONZERO
    for i, h in enumerate(helpers[1:]):
        yield (-helpers[i], literals[i+2], h), GUARD if i == 0 else MIDDLE
    yield (-helpers[-1], literals[-2], literals[-1]), LAST


def proper(rows):
    return all(len(row) == len(set(map(abs, row))) == 3 and 0 not in row for row in rows)


def failing(row, word):
    return not any(word[abs(v)] == (v > 0) for v in row)


def map_with_kernel(color):
    if color not in range(1, 16):
        raise ValueError("colors are the fifteen nonzero four-bit directions")
    pivot = (color & -color).bit_length() - 1
    keep = [j for j in range(4) if j != pivot]
    image = []
    for a in range(16):
        representative = a ^ color if (a >> pivot) & 1 else a
        image.append(sum(((representative >> j) & 1) << i for i, j in enumerate(keep)))
    return image


class KernelFormula:
    def __init__(self, cells, palette):
        self.cells = cells
        self.palette = tuple(palette)
        self.signature = {45*j+t:t for j in range(cells) for t in range(1, 46)}
        self.base = []
        self.cell_ranges = []
        self.chains = []
        template = tuple(cell_template(self.palette))
        for j in range(cells):
            first = len(self.base)
            for signed, allowed in template:
                row = tuple((45*j + abs(v)) * (1 if v > 0 else -1) for v in signed)
                self.base.append((row, allowed))
            self.cell_ranges.append(range(first, len(self.base)))

    def forbid_colors(self, endpoints):
        literals = tuple(45*v+site(i, a) for v, a in endpoints for i in range(3))
        if len(literals) not in (6, 9):
            raise ValueError("this compiler takes binary or ternary color exclusions")
        first = len(self.signature) + 1
        helpers = tuple(range(first, first+len(literals)-3))
        for i, h in enumerate(helpers):
            self.signature[h] = self.signature[literals[2]] if i == 0 else 0
        self.chains.append((literals, helpers))
        self.base.extend(chain_rows(literals, helpers))

    def finish(self):
        self.occurrences = defaultdict(list)
        rows = []
        types = []
        for r, (signed, allowed) in enumerate(self.base):
            clones = tuple(3*r+i+1 for i in range(3))
            for v, z in zip(signed, clones):
                self.occurrences[abs(v)].append(z)
            rows.append(tuple(z if v > 0 else -z for v, z in zip(signed, clones)))
            types.append((tuple(self.signature[abs(v)] for v in signed), allowed))
        q = 3 * len(self.base)
        successor = {}
        for names in self.occurrences.values():
            if len(names) < 2:
                raise ValueError("every semantic site needs at least two occurrences")
            successor.update(zip(names, names[1:] + names[:1]))
        clone_signature = {z:self.signature[v] for v, occurrences in self.occurrences.items()
                           for z in occurrences}
        for z in range(1, q+1):
            n, h = successor[z], q+z
            for s in (1, -1):
                rows.append((-z, n, s*h))
                types.append(((clone_signature[z], clone_signature[n], 0), GUARD))
        for r in range(len(self.base)):
            a, b = q+3*r+1, q+3*r+2
            c = q+3*((r+1) % len(self.base))+3
            for row in ((-a, -b, -c), (-a, b, -c), (a, -b, -c)):
                rows.append(row)
                types.append(((0, 0, 0), ZERO))
        self.rows, self.types = tuple(rows), tuple(types)

    def list_on(self, row_ids):
        return answer_to_types(*(self.types[i] for i in row_ids))

    def lift_colors(self, colors):
        if len(colors) != self.cells or any(a not in self.palette for a in colors):
            raise ValueError("supply one allowed kernel color per cell")
        values = {}
        for j, a in enumerate(colors):
            image = map_with_kernel(a)
            values.update((45*j+site(i, b), (image[b] >> i) & 1)
                          for b in range(1, 16) for i in range(3))
        for literals, helpers in self.chains:
            # A prefix with no true literal must pass its unsatisfied demand along.
            any_true = bool(values[literals[0]] or values[literals[1]])
            for i, h in enumerate(helpers):
                values[h] = int(not any_true)
                any_true = any_true or values[literals[i+2]]
        q = 3*len(self.base)
        return {**{z:values[v] for v, group in self.occurrences.items() for z in group},
                **{q+z:0 for z in range(1, q+1)}}

    def read_cells(self, word):
        results = []
        for j, rows in enumerate(self.cell_ranges):
            names = range(45*j+1, 45*j+46)
            bits = []
            for v in names:
                observed = {word[z] for z in self.occurrences[v]}
                if len(observed) != 1:
                    break
                bits.append(observed.pop())
            if len(bits) != 45 or any(failing(self.rows[r], word) for r in rows):
                results.append(None)
                continue
            kernel = [a for a in self.palette if not any(bits[site(i, a)-1] for i in range(3))]
            if not kernel:
                raise ArithmeticError("a four-to-three binary linear map has a nonzero kernel")
            results.append(min(kernel))
        return results


def from_graph(vertices, edges):
    if vertices < 1 or any(not 0 <= u < v < vertices for u, v in edges):
        raise ValueError("expected ordered edges on a nonempty simple graph")
    encoded = KernelFormula(vertices, range(1, 16))
    for u, v in edges:
        for a in range(1, 16):
            encoded.forbid_colors(((u, a), (v, a)))
    encoded.finish()
    return encoded


def from_sat(clauses):
    if not clauses or not proper(clauses):
        raise ValueError("expected a nonempty proper ternary formula")
    atoms = [v for row in clauses for v in row]
    groups = defaultdict(list)
    for p, lit in enumerate(atoms):
        groups[abs(lit)].append(p)
    encoded = KernelFormula(len(atoms), (1, 2))
    for p_list in groups.values():
        for p, q in combinations(p_list, 2):
            encoded.forbid_colors(((p, 1), (q, 2)))
            encoded.forbid_colors(((p, 2), (q, 1)))
    for k, row in enumerate(clauses):
        encoded.forbid_colors(tuple((3*k+j, 1 if lit > 0 else 2) for j, lit in enumerate(row)))
    encoded.finish()
    return encoded


def lift_sat(encoded, clauses, word):
    return encoded.lift_colors([1+word[abs(v)] for row in clauses for v in row])


def recover_sat(encoded, clauses, word):
    groups = defaultdict(list)
    recovered = encoded.read_cells(word)
    for i, literal in enumerate(v for row in clauses for v in row):
        bit = recovered[i]
        if bit is not None:
            groups[abs(literal)].append(bit-1)
        else:
            groups[abs(literal)]
    return {v:int(2*sum(bits) > len(bits)) for v, bits in groups.items()}


def _regular_types_and_cycles(rows):
    """Recover the numbered occurrence cycles and their admissible proof types."""
    if not rows or len(rows) % 4900:
        raise ValueError("the regular image has exactly 4900 rows per input clause")
    m = len(rows)//4900
    raw = len(rows)//10
    q = 3*raw
    successor = {}
    for z in range(1, q+1):
        plus, minus = rows[raw+2*z-2:raw+2*z]
        if len(plus) != 3 or plus[0] != -z or plus[2] != q+z or not 1 <= plus[1] <= q:
            raise ValueError("unrecognized clone guard")
        if plus[1] == z or tuple(minus) != (plus[0], plus[1], -plus[2]):
            raise ValueError("unpaired guard literals")
        successor[z] = plus[1]
    if set(successor.values()) != set(successor):
        raise ValueError("clone successors must form cycles")
    root = {}
    for z in successor:
        n = z
        while n not in root:
            root[n] = z
            n = successor[n]
    signatures = {}
    allowances = []
    def assign(z, s):
        if signatures.setdefault(root[abs(z)], s) != s:
            raise ValueError("one clone class has incompatible public signatures")

    for _ in range(3*m):
        for template, allowed in cell_template((1, 2)):
            row = rows[len(allowances)]
            for z, v in zip(row, template):
                if (z > 0) != (v > 0):
                    raise ValueError("incorrect public linear or palette row")
                assign(z, abs(v))
            allowances.append(allowed)
    for length, count in ((6, 12*m), (9, m)):
        for _ in range(count):
            start = len(allowances)
            chain = rows[start:start+length-2]
            assign(chain[0][2], signatures[root[abs(chain[1][1])]])
            for row in chain[1:-1]:
                assign(row[2], 0)
            allowances.extend([NONZERO, GUARD] + [MIDDLE]*(length-5) + [LAST])
    if len(allowances) != raw:
        raise ValueError("incorrect number of primitive rows")
    types = []
    for r, (row, allowed) in enumerate(zip(rows, allowances)):
        if tuple(abs(v) for v in row) != tuple(range(3*r+1, 3*r+4)):
            raise ValueError("the original clone names are out of order")
        if any(not any((value >> i) & 1 == (v > 0) for i, v in enumerate(row)) for value in allowed):
            raise ValueError("a public face violates a numbered clause")
        types.append((tuple(signatures[root[abs(v)]] for v in row), allowed))
    for z in range(1, q+1):
        s = signatures[root[z]]
        types.extend([((s, s, 0), GUARD)] * 2)
    for r in range(raw):
        a, b, c = q+3*r+1, q+3*r+2, q+3*((r+1) % raw)+3
        if tuple(map(tuple, rows[raw+2*q+3*r:raw+2*q+3*r+3])) != (
                (-a, -b, -c), (-a, b, -c), (a, -b, -c)):
            raise ValueError("unrecognized connectors")
        types.extend([((0,0,0), ZERO)] * 3)
    used = set(types)
    for a in used:
        for b in used:
            answer_to_types(a, b)
    return tuple(types), root


def public_types_from_regular_print(rows):
    """Read the proof types from the numbered five-occurrence SAT image alone."""
    return _regular_types_and_cycles(rows)[0]


def original_from_regular_print(rows):
    """Recover the Boolean source up to renaming and certify by exactly reprinting it."""
    types, root = _regular_types_and_cycles(rows)
    m = len(rows)//4900
    node_for = {}
    for cell in range(3*m):
        for r in range(145*cell, 145*(cell+1)):
            for z, sig in zip(rows[r], types[r][0]):
                if node_for.setdefault(root[abs(z)], (cell, sig)) != (cell, sig):
                    raise ValueError("a linear cell identity crosses two distinct node positions")

    parent = list(range(3*m))
    def representative(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def endpoints(start, count):
        chain = rows[start:start+count-2]
        leaves = [*chain[0][:2], *(r[1] for r in chain[1:-1]), *chain[-1][1:]]
        result = []
        for k in range(0, count, 3):
            info = [node_for[root[abs(v)]] for v in leaves[k:k+3]]
            j, a = info[0]
            if a not in (1,2) or info != [(j,site(i,a)) for i in range(3)]:
                raise ValueError("malformed Boolean endpoint on a printed color chain")
            result.append((j,a))
        return result

    start = 435*m
    for _ in range(12*m):
        (p, _), (q, _) = endpoints(start, 6)
        left, right = representative(p), representative(q)
        parent[max(left, right)] = min(left, right)
        start += 4
    source = []
    for k in range(m):
        banned = endpoints(start, 9)
        if [p for p,a in banned] != list(range(3*k,3*k+3)):
            raise ValueError("a source clause uses the wrong occurrence positions")
        source.append(tuple((representative(p)+1)*(1 if a == 1 else -1) for p,a in banned))
        start += 7
    encoded = from_sat(source)
    if encoded.rows != tuple(map(tuple, rows)):
        raise ValueError("the recovered source does not reproduce the supplied rows")
    return tuple(source), encoded


def seven_eighths_word(clauses):
    """Set bits by conditional expectation of the number of failed ternary rows."""
    if not proper(clauses):
        raise ValueError("conditional costs require three distinct variables per clause")
    incident = defaultdict(list)
    for row in clauses:
        for lit in row:
            incident[abs(lit)].append(row)
    word = {}
    for v, nearby in incident.items():
        costs = []
        for bit in (0, 1):
            word[v] = bit
            price = 0
            for row in nearby:
                if not any(word.get(abs(t)) == (t > 0) for t in row):
                    unknown = sum(abs(t) not in word for t in row)
                    price += 1 << (3-unknown)
            costs.append(price)
        word[v] = int(costs[1] < costs[0])
    return word


def near_word_from_regular_print(rows):
    source, encoded = original_from_regular_print(rows)
    return lift_sat(encoded, source, seven_eighths_word(source))
