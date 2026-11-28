"""Recognize 15-site OR/XOR stars and decode exterior row errors on punctured scopes."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass

from ordinary_pairs_in_warm_syndrome_preparation import local_losses, printed_terms
from preparing_the_warm_xor_loss_record import CoreDecoder, default_soft_rounds, selected_bits, xor_masks
from quantum_source_fingerprint import both_transforms


@dataclass(frozen=True)
class FusedStar:
    sites: tuple
    clauses: tuple
    center: tuple
    sign: int

    def losses(self):
        bit = {v: k for k, v in enumerate(self.sites)}
        parity_mask = sum(1 << bit[v] for v in self.center)
        ordinary = local_losses(self.clauses, self.sites)
        return [cost + (((x & parity_mask).bit_count() % 2) ^ self.sign)
                for x, cost in enumerate(ordinary)]

    def coefficients(self):
        """Unnormalized Walsh coefficients in Z[sqrt(14)], with common scale 4^7."""
        values = []
        for loss in self.losses():
            coefficient = 4**(7-loss) * 14**(loss//2)
            values.append((0, coefficient) if loss % 2 else (coefficient, 0))
        return both_transforms(values)


def recognize_stars(clauses):
    pairs, retained = printed_terms(clauses)
    owner = {v: i for i, pair in enumerate(pairs) for v in pair.sites}
    if len(owner) != 5 * len(pairs):
        raise ValueError("ordinary pairs must have disjoint five-site supports")
    stars, used, exterior = [], set(), []
    for scope, sign in retained:
        if any(v not in owner for v in scope):
            exterior.append((scope, sign))
            continue
        touched = {owner[v] for v in scope}
        if (len(touched) != 3 or not touched.isdisjoint(used)
                or any(v == pairs[owner[v]].shared for v in scope)):
            raise ValueError("invalid crossing of the ordinary pairs")
        used.update(touched)
        members = [pairs[i] for i in sorted(touched)]
        sites = tuple(sorted(v for pair in members for v in pair.sites))
        local = tuple(row for pair in members for row in pair.clauses)
        stars.append(FusedStar(sites, local, scope, sign))
    if len(used) != len(pairs):
        raise ValueError("ordinary pair lacks its retained crossing XOR")
    return tuple(stars), tuple(exterior)


def separated_pairs(rows, distance=16):
    """Test that different two-site rows are more than distance row-sharing steps apart."""
    sources = {i: i for i, row in enumerate(rows) if len(row) == 2}
    return _separated_sources(rows, sources, distance)


def _separated_sources(rows, sources, distance):
    count = len(rows)
    graph = defaultdict(list)
    for i, row in enumerate(rows):
        for v in row:
            graph[i].append(count+v)
            graph[count+v].append(i)
    visited = {i: (group, 0) for i, group in sources.items()}
    pending = deque(sources)
    while pending:
        node = pending.popleft()
        source, depth = visited[node]
        if depth >= distance:
            continue
        for other in graph[node]:
            if other not in visited:
                visited[other] = (source, depth+1)
                pending.append(other)
            else:
                other_source, other_depth = visited[other]
                if other_source != source and depth + 1 + other_depth <= 2*distance:
                    return False
    return True


def binary_row_blocks(rows, distance=16):
    """Group isolated binary rows and touching pairs, or return None on a failed test."""
    binary = {i: frozenset(row) for i, row in enumerate(rows) if len(row) == 2}
    incident = defaultdict(list)
    for i, sites in binary.items():
        for site in sites:
            incident[site].append(i)
    groups = {}
    for i, sites in binary.items():
        neighbors = {j for site in sites for j in incident[site] if j != i}
        if len(neighbors) > 1:
            return None
        if neighbors:
            mate, = neighbors
            if len(sites & binary[mate]) != 1:
                return None
            groups[i] = min(i, mate)
        else:
            groups[i] = i
    if not _separated_sources(rows, groups, distance):
        return None
    members = defaultdict(list)
    for i, group in groups.items():
        members[group].append(i)
    return tuple(tuple(block) for block in members.values())


class FusedRecordDecoder:
    def __init__(self, clauses, *, allow_touching_pairs=False):
        self.stars, self.exterior = recognize_stars(clauses)
        protected = {v for star in self.stars for v in star.sites}
        self.names = tuple(sorted(protected | {v for scope, _ in self.exterior for v in scope}))
        bit = {v: k for k, v in enumerate(self.names)}
        self.star_bits = tuple(tuple(bit[v] for v in star.sites) for star in self.stars)
        self.protected_mask = sum(1 << bit[v] for v in protected)
        self.masks = tuple(sum(1 << bit[v] for v in scope) for scope, _ in self.exterior)
        degree = Counter(v for scope, _ in self.exterior for v in scope if v not in protected)
        self.private, self.core_indices, projected = [], [], []
        for i, (scope, _) in enumerate(self.exterior):
            fresh = [v for v in scope if v not in protected and degree[v] == 1]
            if len(fresh) >= 2:
                self.private.append((i, bit[fresh[0]]))
                continue
            outside = tuple(bit[v] for v in scope if v not in protected)
            if len(outside) < 2:
                raise ValueError("an exterior core row needs at least two unprotected sites")
            self.core_indices.append(i)
            projected.append(outside)
        self.projected = tuple(projected)
        size = max(1, len(self.exterior) + 7*len(self.stars))
        repetitions = default_soft_rounds(size)
        if allow_touching_pairs:
            blocks = binary_row_blocks(projected)
            geometry = blocks is not None
            self.touching_pairs = tuple(tuple(self.core_indices[i] for i in block)
                                        for block in blocks or () if len(block) == 2)
            soft = 6 + 3*repetitions
        else:
            geometry = separated_pairs(projected)
            self.touching_pairs = ()
            soft = 3 + 2*repetitions
        self.core = (CoreDecoder(projected, 8, soft, allow_pairs=True,
                                 marking_depth=9 + soft if allow_touching_pairs else 10 + soft)
                     if projected else None)
        self.certified = geometry and (not self.core or self.core.independent)

    def pair_histories(self, pair):
        """Yield (local row bits, outside mask, protected mask, sign, power of t)."""
        left, right = pair
        for bits in range(4):
            mask = 0
            minus = 0
            for flag, i in ((1, left), (2, right)):
                if bits & flag:
                    mask ^= self.masks[i]
                    minus ^= self.exterior[i][1]
            yield (bits, mask & ~self.protected_mask, mask & self.protected_mask,
                   (-1)**minus, bits.bit_count())

    def decode(self, syndrome):
        private = sum(((syndrome >> v) & 1) << i for i, v in self.private)
        outside = (syndrome ^ xor_masks(self.masks, private)) & ~self.protected_mask
        core = self.core.decode(outside) if self.core else 0
        errors = private | sum(1 << self.core_indices[i] for i in selected_bits(core))
        residual = syndrome ^ xor_masks(self.masks, errors)
        symbols = tuple(sum(((residual >> b) & 1) << j for j, b in enumerate(bits))
                        for bits in self.star_bits)
        return errors, symbols
