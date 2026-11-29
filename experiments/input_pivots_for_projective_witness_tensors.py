"""Discover signed witness products, extract actual Boolean prefix minors, and contract them."""

from collections import defaultdict
from itertools import combinations, product
from math import prod


def implication_components(edges):
    """Iterative two-pass SCCs of binary implications, including long clone cycles."""
    graph, reverse = defaultdict(list), defaultdict(list)
    for a, b in edges:
        graph[a].append(b)
        reverse[b].append(a)
    seen, finished = set(), []
    for start in list(graph):
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(graph[start]))]
        while stack:
            v, remaining = stack[-1]
            w = next(remaining, None)
            if w is None:
                finished.append(v)
                stack.pop()
            elif w not in seen:
                seen.add(w)
                stack.append((w, iter(graph[w])))
    seen.clear()
    for start in reversed(finished):
        if start in seen:
            continue
        seen.add(start)
        component = []
        stack = [start]
        while stack:
            v = stack.pop()
            component.append(v)
            for w in reverse[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        yield component


def signed_quotient(rows, order, *, project_ternary=True):
    """Return x_v = x_root XOR flip, with root 0 fixed to zero, and residual signed packets."""
    mapping = {name: (name, 0) for name in order}
    if len(mapping) != len(order) or any(v <= 0 for v in order):
        raise ValueError("expected distinct positive variable names")
    if any(len(row) != 3 or len(set(map(abs, row))) != 3 or
           any(abs(v) not in mapping for v in row) for row in rows):
        raise ValueError("expected proper signed ternary clauses on the named variables")
    while True:
        packets = defaultdict(set)
        for row in rows:
            bad = {}
            for literal in row:
                root, flip = mapping[abs(literal)]
                value = int(literal < 0) ^ flip
                if (root == 0 and value) or (root in bad and bad[root] != value):
                    break
                if root:
                    bad[root] = value
            else:
                if not bad:
                    return mapping, None
                scope = tuple(sorted(bad))
                packets[scope].add(tuple(bad[v] for v in scope))

        relations = defaultdict(list)
        implications = set()
        for scope, forbidden in packets.items():
            allowed = [w for w in product((0, 1), repeat=len(scope)) if w not in forbidden]
            if not allowed:
                return mapping, None
            for i, v in enumerate(scope):
                if all(w[i] == allowed[0][i] for w in allowed):
                    relations[0].append((v, allowed[0][i]))
                    relations[v].append((0, allowed[0][i]))
            if len(scope) == 3 and not project_ternary:
                continue
            for (i, v), (j, w) in combinations(enumerate(scope), 2):
                projected = {(word[i], word[j]) for word in allowed}
                for a, b in product((0, 1), repeat=2):
                    if (a, b) not in projected:
                        implications.add(((v, a), (w, 1-b)))
                        implications.add(((w, b), (v, 1-a)))
        for component in implication_components(implications):
            (v, a), *rest = component
            for w, b in rest:
                if v == w and a != b:
                    return mapping, None
                relations[v].append((w, a ^ b))
                relations[w].append((v, a ^ b))
        if not relations:
            return mapping, packets
        merged = {}
        for start in sorted(relations):
            if start in merged:
                continue
            merged[start] = (start, 0)
            stack = [start]
            while stack:
                v = stack.pop()
                for w, parity in relations[v]:
                    expected = (start, merged[v][1] ^ parity)
                    if w not in merged:
                        merged[w] = expected
                        stack.append(w)
                    elif merged[w] != expected:
                        return mapping, None
        for name, (root, flip) in mapping.items():
            new_root, delta = merged.get(root, (root, 0))
            mapping[name] = new_root, flip ^ delta


def clause_cover(scopes, budget):
    edges = sorted({pair for scope in scopes for pair in combinations(scope, 2)})

    def search(chosen):
        edge = next(((v, w) for v, w in edges if v not in chosen and w not in chosen), None)
        if edge is None:
            return tuple(sorted(chosen))
        if len(chosen) == budget:
            return None
        for v in edge:
            found = search(chosen | {v})
            if found is not None:
                return found
        return None

    return search(set())


def conditioned_products(packets, cover):
    """Each surviving cover word gives one disjoint product on the signed classes."""
    terms = []
    for bits in product((0, 1), repeat=len(cover)):
        pins = dict(zip(cover, bits))
        for scope, forbidden in packets.items():
            remaining = [v for v in scope if v not in pins]
            if not remaining:
                if tuple(pins[v] for v in scope) in forbidden:
                    break
                continue
            v, = remaining
            allowed = [b for b in (0, 1)
                       if tuple(b if w == v else pins[w] for w in scope) not in forbidden]
            if not allowed:
                break
            if len(allowed) == 1:
                pins[v] = allowed[0]
        else:
            terms.append(pins)
    return terms


def independent_indices(vectors, prime):
    basis = {}
    selected = []
    for index, vector in enumerate(vectors):
        row = list(vector)
        for col, pivot in sorted(basis.items()):
            coefficient = row[col]
            if coefficient:
                row = [(a - coefficient*b) % prime for a, b in zip(row, pivot)]
        lead = next((i for i, value in enumerate(row) if value % prime), None)
        if lead is not None:
            scale = pow(row[lead], -1, prime)
            basis[lead] = [value * scale % prime for value in row]
            selected.append(index)
    return selected


def solve_left(matrix, target, prime):
    """Return coefficients c with c M = target for a square nonsingular pivot minor."""
    aug = [list(col) + [rhs] for col, rhs in zip(zip(*matrix), target)]
    for i in range(len(aug)):
        pivot = next(j for j in range(i, len(aug)) if aug[j][i] % prime)
        aug[i], aug[pivot] = aug[pivot], aug[i]
        scale = pow(aug[i][i], -1, prime)
        aug[i] = [v * scale % prime for v in aug[i]]
        for j, row in enumerate(aug):
            if i != j and row[i]:
                aug[j] = [(a-row[i]*b) % prime for a, b in zip(row, aug[i])]
    return [row[-1] for row in aug]


class WitnessProducts:
    def __init__(self, rows, order, cover_budget):
        if cover_budget < 0:
            raise ValueError("expected a nonnegative cover bound")
        self.order = tuple(order)
        mapping, packets = signed_quotient(tuple(rows), self.order)
        self.cover = None if packets is None else clause_cover(packets, cover_budget)
        if packets is not None and self.cover is None:
            raise ValueError("no residual cover within the bound")
        self.terms = [] if packets is None else conditioned_products(packets, self.cover)
        self.groups = defaultdict(int)
        self.flips = 0
        for i, name in enumerate(self.order):
            root, flip = mapping[name]
            self.groups[root] |= 1 << i
            self.flips |= flip << i
        self.full = (1 << len(self.order)) - 1
        self.equalities = [mask for root, mask in self.groups.items() if root and mask.bit_count() > 1]
        self.fixed_masks = []
        for pins in self.terms:
            zero = self.groups.get(0, 0)
            one = 0
            for root, value in pins.items():
                if value:
                    one |= self.groups[root]
                else:
                    zero |= self.groups[root]
            self.fixed_masks.append((zero, one))

    def accepts(self, word):
        values = (word ^ self.flips) & self.full
        if any((values & mask) not in (0, mask) for mask in self.equalities):
            return False
        return any(not (values & zero or ~values & one) for zero, one in self.fixed_masks)

    def direct_score(self, weights, prime):
        if len(weights) != len(self.order):
            raise ValueError("one activity per named site is required")
        products = {}
        for root, mask in self.groups.items():
            values = [1, 1]
            while mask:
                bit = mask & -mask
                i = bit.bit_length() - 1
                flip = int(bool(self.flips & bit))
                for x in (0, 1):
                    values[x] = values[x] * weights[i][x ^ flip] % prime
                mask ^= bit
            products[root] = values
        total = 0
        for pins in self.terms:
            value = products.get(0, (1, 1))[0]
            for root, pair in products.items():
                if root:
                    value = value * (pair[pins[root]] if root in pins else sum(pair)) % prime
            total = (total + value) % prime
        return total

    def feature_map(self, side, width_bound):
        crossing = {root: (mask & side) & -(mask & side) for root, mask in self.groups.items()
                    if root and mask & side and mask & ~side}
        blocks = [tuple(bit for root, bit in crossing.items() if root not in pins)
                  for pins in self.terms]
        if any(len(bits) > width_bound for bits in blocks):
            raise ValueError("too many free signed classes cross the specified cut")
        sizes = [1 << len(bits) for bits in blocks]
        dimension = sum(sizes)
        equalities = [mask & side for mask in self.equalities if (mask & side).bit_count() > 1]

        def features(word):
            vector = [0] * dimension
            values = (word ^ self.flips) & side
            if any((values & mask) not in (0, mask) for mask in equalities):
                return vector
            offset = 0
            for (zero, one), bits, size in zip(self.fixed_masks, blocks, sizes):
                if not ((values & zero) or (~values & side & one)):
                    state = sum(1 << j for j, bit in enumerate(bits) if values & bit)
                    vector[offset + state] = 1
                offset += size
            return vector
        return features

    def pivots(self, prime, width_bound):
        if not self.terms:
            return None
        n = len(self.order)
        def sweep(prefix):
            result = {}
            words = [0]
            for cut in (range(1, n) if prefix else range(n-1, 0, -1)):
                bit = 1 << (cut-1 if prefix else cut)
                part = (1 << cut) - 1
                feature = self.feature_map(part if prefix else self.full ^ part, width_bound)
                candidates = [candidate for word in words for candidate in (word, word | bit)]
                vectors = [feature(word) for word in candidates]
                take = independent_indices(vectors, prime)
                words = [candidates[i] for i in take]
                result[cut] = words, [vectors[i] for i in take]
            return result

        left, right = sweep(True), sweep(False)
        minors = []
        for cut in range(1, n):
            prefixes, a = left[cut]
            suffixes, b = right[cut]
            pairing = [[sum(x*y for x, y in zip(row, col)) % prime for col in b] for row in a]
            rows = independent_indices(pairing, prime)
            cols = independent_indices(zip(*(pairing[i] for i in rows)), prime)
            minors.append(([prefixes[i] for i in rows], [suffixes[j] for j in cols],
                           [[pairing[i][j] for j in cols] for i in rows]))
        return minors

    def cross_score(self, weights, prime, minors):
        if len(weights) != len(self.order):
            raise ValueError("one activity per named site is required")
        if minors is None:
            return 0
        prefixes, coefficients = [0], [1]
        for i, pair in enumerate(weights):
            suffixes = minors[i][1] if i < len(minors) else [0]
            values = []
            for suffix in suffixes:
                total = 0
                for prefix, coefficient in zip(prefixes, coefficients):
                    word = prefix | suffix
                    total += coefficient * (pair[0]*self.accepts(word)
                                            + pair[1]*self.accepts(word | (1 << i)))
                values.append(total % prime)
            if i == len(minors):
                return values[0]
            prefixes, _, matrix = minors[i]
            coefficients = solve_left(matrix, values, prime)
        return int(self.accepts(0))


def signed_padding_factor(rows, core_order, weights, prime):
    """Separate the core rows and compute the signed exterior factor with all named activities."""
    core_names = set(core_order)
    core_rows, joins = [], []
    packets = defaultdict(set)
    for row in rows:
        scope = tuple(sorted(map(abs, row)))
        if len(scope) != 3 or len(set(scope)) != 3 or not set(scope) <= weights.keys():
            raise ValueError("expected proper named ternary rows with supplied activities")
        if core_names.issuperset(scope):
            core_rows.append(row)
        elif core_names.isdisjoint(scope):
            packets[scope].add(tuple(int(-v in row) for v in scope))
        else:
            joins.append(row)
    pins = [scope for scope, bad in packets.items() if len(bad) == 7]
    if len(joins) != 1 or len(pins) != 1:
        raise ValueError("expected one connector clause and one pinned exterior triple")
    pads, = pins
    bad = packets.pop(pads)
    pad_word, = (w for w in product((0, 1), repeat=3) if w not in bad)
    fixed = dict(zip(pads, pad_word))
    join_names = set(map(abs, joins[0]))
    join_path = join_names - core_names - set(pads)
    if (len(join_names & core_names) != 1 or len(join_path) != 1 or
        not any(abs(v) in fixed and fixed[abs(v)] == int(v > 0) for v in joins[0])):
        raise ValueError("connector must hold on the fixed exterior pad")

    by_pair = defaultdict(list)
    for scope, forbidden in packets.items():
        if len(forbidden) != 2 or not set(pads).isdisjoint(scope):
            raise ValueError("expected signed not-all-equal path packets")
        a, b = forbidden
        if not all(x != y for x, y in zip(a, b)):
            raise ValueError("expected opposite forbidden corners")
        for pair in combinations(scope, 2):
            by_pair[pair].append(scope)
    neighbors = {scope: [] for scope in packets}
    for scopes in by_pair.values():
        if len(scopes) > 2:
            raise ValueError("a consecutive pair can belong to at most two triples")
        if len(scopes) == 2:
            a, b = scopes
            neighbors[a].append(b)
            neighbors[b].append(a)
    if any(len(adjacent) > 2 for adjacent in neighbors.values()):
        raise ValueError("expected a path of overlapping triples")
    ends = [s for s, adjacent in neighbors.items() if len(adjacent) <= 1]
    if not ends:
        raise ValueError("missing path endpoint")
    first = next((s for s in ends if join_path.issubset(s)), None)
    if first is None:
        raise ValueError("connector path variable must lie in an end triple")

    choices = tuple(product((0, 1), repeat=3))
    values = {word: prod(weights[v][bit] for v, bit in zip(first, word)) % prime
              for word in choices if word not in packets[first]}
    used = set(first)
    previous, scope = None, first
    for _ in range(1, len(packets)):
        following = [s for s in neighbors[scope] if s != previous]
        if len(following) != 1:
            raise ValueError("disconnected exterior path")
        new, = following
        shared = sorted(set(scope) & set(new))
        fresh = set(new) - used
        if len(shared) != 2 or len(fresh) != 1:
            raise ValueError("each following triple must introduce one site")
        v, = fresh
        left = [scope.index(w) for w in shared]
        right = [new.index(w) for w in shared]
        projected = defaultdict(int)
        for bits, value in values.items():
            projected[tuple(bits[i] for i in left)] += value
        position = new.index(v)
        values = {bits: projected[tuple(bits[i] for i in right)] * weights[v][bits[position]] % prime
                  for bits in choices if bits not in packets[new]}
        used.add(v)
        previous, scope = scope, new
    if core_names | used | set(pads) != weights.keys():
        raise ValueError("activities must name exactly the core, path and pads")
    outer = sum(values.values()) * prod(weights[v][bit] for v, bit in fixed.items()) % prime
    return core_rows, outer


def padded_cross_score(rows, core_order, weights, prime, cover_budget, width_bound):
    """Recover the signed path and connector from the print using the supplied core names."""
    core_rows, outer = signed_padding_factor(rows, core_order, weights, prime)
    core = WitnessProducts(core_rows, core_order, cover_budget)
    minors = core.pivots(prime, width_bound)
    return outer * core.cross_score([weights[v] for v in core_order], prime, minors) % prime
