"""Determine which locally matched quartet errors extend to the received signed equations."""

from collections import defaultdict

from affine_product_side_search import solve_rows


def parity(value):
    return value.bit_count() & 1


def odd_address_constant(present, rhs):
    """The three address coordinates when the twin differences are zero."""
    return sum((1 ^ parity(rhs & present & mask)) << j
               for j, mask in enumerate((0x55, 0x33, 0x0f)))


def odd_address(constant, differences):
    return constant ^ differences ^ (7 * parity(differences))


def affine_words(origin, directions):
    """Enumerate an affine image with independent directions, changing one per step."""
    value = origin
    yield value
    for i in range(1, 1 << len(directions)):
        value ^= directions[(i & -i).bit_length() - 1]
        yield value


def location_basis(origin, directions, encode):
    """Keep one domain direction per independently reachable change of addresses."""
    baseline = encode(origin)
    pivots = {}
    selected = []
    for direction in directions:
        image = encode(origin ^ direction) ^ baseline
        while image:
            j = image.bit_length() - 1
            if j not in pivots:
                pivots[j] = image
                selected.append(direction)
                break
            image ^= pivots[j]
    return selected


class MatchingOffsets:
    def __init__(self, received):
        self.received = received
        self.keys = tuple(received.groups)
        self.masks = [sum(1 << i for i in key) for key in self.keys]
        self.constants = {}
        self.clean = []
        incidents = defaultdict(list)
        for g, key in enumerate(self.keys):
            rhs, present = received.rhs[g], received.present[g]
            if parity(rhs):
                constant = odd_address_constant(present, rhs)
                self.constants[g] = constant
                for j, i in enumerate(key):
                    incidents[i].append((self.masks[g] ^ (1 << i), (constant >> j) & 1))
            else:
                reference = int(present == 0x96)
                for j in (1, 2):
                    other = reference ^ 1 ^ (1 << j)
                    self.clean.append(((1 << key[0]) | (1 << key[j]),
                                       ((rhs >> reference) ^ (rhs >> other)) & 1))
        self.matching = []
        for constraints in incidents.values():
            if len(constraints) > 2:
                raise ValueError("three odd quartets need distinct sites on one two-site fiber")
            if len(constraints) == 2:
                (a, x), (b, y) = constraints
                self.matching.append((a ^ b, 1 ^ x ^ y))
        self.origin, self.directions = self.local_space()
        self.locations = location_basis(self.origin, self.directions, self.packed_addresses)
        self.rows = {(g, t): i for i, (g, t) in enumerate(zip(received.group_ids,
                                                               received.patterns))
                     if g in self.constants}

    def local_space(self, require_matching=True):
        equations = self.clean + (self.matching if require_matching else [])
        solution = solve_rows(equations, len(self.received.fibers))
        if solution is None:
            raise ValueError("the received local equations are inconsistent")
        origin, basis = solution
        return origin, [v for v in basis if v]

    def _differences(self, g, d):
        return sum(((d >> i) & 1) << j for j, i in enumerate(self.keys[g]))

    def address(self, g, d):
        return odd_address(self.constants[g], self._differences(g, d))

    def packed_addresses(self, d):
        return sum(self.address(g, d) << (3 * j) for j, g in enumerate(self.constants))

    def errors(self, d):
        return tuple(sorted(self.rows[g, self.address(g, d)] for g in self.constants))

    def high_bits(self, d):
        """The base-row intercepts after local correction at the specified differences."""
        bits = 0
        for g, present in enumerate(self.received.present):
            reference = int(present == 0x96)
            hit = g in self.constants and self.address(g, d) == reference
            value = ((self.received.rhs[g] >> reference) & 1) ^ hit
            if reference:
                value ^= (d >> self.keys[g][0]) & 1
            bits |= value << g
        return bits

    def base_checks(self):
        """Return a basis of dependencies of the rows of the base incidence matrix."""
        pivots = {}
        checks = []
        for g, mask in enumerate(self.masks):
            selected = 1 << g
            while mask:
                j = mask.bit_length() - 1
                if j not in pivots:
                    pivots[j] = mask, selected
                    break
                old, relation = pivots[j]
                mask ^= old
                selected ^= relation
            else:
                checks.append(selected)
        return checks

    def global_affine_space(self):
        """Solve affine global checks, returning None if inconsistent; flag any quadratic term."""
        checks = self.base_checks()
        def syndrome(d):
            intercepts = self.high_bits(d)
            return sum(parity(c & intercepts) << i for i, c in enumerate(checks))
        origin, basis = self.origin, self.directions
        constant = syndrome(origin)
        columns = [syndrome(origin ^ v) ^ constant for v in basis]
        for j, v in enumerate(basis):
            for i in range(j):
                if syndrome(origin ^ v ^ basis[i]) != constant ^ columns[i] ^ columns[j]:
                    raise ValueError("a base check is genuinely quadratic on the local offsets")
        linear = [(sum(((col >> j) & 1) << i for i, col in enumerate(columns)),
                   (constant >> j) & 1) for j in range(len(checks))]
        solution = solve_rows(linear, len(basis))
        if solution is None:
            return None
        def unpack(coeffs):
            value = 0
            while coeffs:
                bit = coeffs & -coeffs
                value ^= basis[bit.bit_length() - 1]
                coeffs ^= bit
            return value
        point, free = solution
        return origin ^ unpack(point), [unpack(v) for v in free if v]

    def matching_witnesses(self):
        """One certified raw word per feasible location list, at cost 2^location_rank poly(s)."""
        for d in affine_words(self.origin, self.locations):
            errors = self.errors(d)
            try:
                word, loss = self.received.witness(errors)
            except ValueError:
                continue
            yield errors, word, loss
