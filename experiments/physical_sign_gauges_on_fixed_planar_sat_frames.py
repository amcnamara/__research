"""Recover hidden even free-site sign changes on a publicly registered planar SAT template."""
from collections import defaultdict

from canceling_unobserved_star_components_in_activity_polynomials import indices
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def named_sites(receiver, mask):
    native = receiver.native
    return tuple(sorted(abs(native.mapping[native.sites[i]]) for i in indices(mask)))


def physical(receiver, canonical, sites=None):
    native = receiver.native
    take = range(len(native.sites)) if sites is None else indices(sites)
    word = {}
    for i in take:
        rail = native.mapping[native.sites[i]]
        word[abs(rail)] = 1 ^ ((canonical >> i) & 1) ^ int(rail < 0)
    return word


def canonical(receiver, word):
    native = receiver.native
    return sum((1 ^ word[abs(native.mapping[v])] ^ int(native.mapping[v] < 0)) << i
               for i, v in enumerate(native.sites))


def public_rows(receiver):
    native = receiver.native
    result = []
    for pivot, (scope, target) in zip(native.checks.pivots, receiver.fibers.records, strict=True):
        rails = [native.mapping[native.sites[i]] for i in indices(scope)]
        if len(rails) != 60 or len(set(map(abs, rails))) != 60:
            raise ValueError("the received scope must have sixty distinct physical names")
        result.append((abs(native.mapping[pivot]), tuple(sorted(map(abs, rails))),
                       target ^ (sum(v < 0 for v in rails) % 2)))
    return tuple(sorted(result))


def pin_frame(receiver):
    reader = ObservedFramePrices.received(receiver)
    hard = reader.section(0, adjust_pins=True) ^ reader.pinned
    return reader, physical(receiver, hard, reader.pinned)


def free_groups(reader, receiver):
    return tuple(sorted(named_sites(receiver, g) for g in reader.bundles if not g & reader.pinned))


def even_gauge(bundles, rng):
    flip = set()
    for sites in bundles:
        local = [v for v in sites[:-1] if rng.getrandbits(1)]
        flip.update(local)
        if len(local) % 2:
            flip.add(sites[-1])
    return frozenset(flip)


def replace_signs(raw, flip):
    return tuple(tuple(-v if abs(v) in flip else v for v in row) for row in raw)


def transported(word, flip):
    return {name: bit ^ int(name in flip) for name, bit in word.items()}


def complete_even(probed, groups, omitted):
    flip = set(probed)
    for sites, last in zip(groups, omitted, strict=True):
        if sum(v in flip for v in sites) % 2:
            flip.add(last)
    return frozenset(flip)


def read_gauge(base, query_sign, groups):
    """Query just one received literal sign at each of 29 declared sites per group."""
    omitted = [g[-1] for g in groups]
    required = {v for g in groups for v in g[:-1]}
    address = {}
    for i, row in enumerate(base):
        for j, lit in enumerate(row):
            v = abs(lit)
            if v in required and v not in address:
                address[v] = (i, j)
    if set(address) != required:
        raise ValueError("one of the declared free sites has no physical occurrence")
    flip = [v for v, (i, j) in address.items() if query_sign(i, j) != (base[i][j] > 0)]
    return complete_even(flip, groups, omitted)


class ScoreGaugeReader:
    """Build full trial words from the base template. Only their observed losses access the new file."""

    def __init__(self, receiver, groups, pins):
        native = receiver.native
        anchor = max(abs(lit) for row in native.source for lit in row) + 1
        cursor = anchor
        markers = defaultdict(lambda: defaultdict(list))
        self.neutral = {abs(v): int(v < 0) for v in native.mapping.values()}
        self.neutral.update(pins)
        free = {v for group in groups for v in group}
        for row in native.source:
            for lit in row:
                right, helper = native.mapping[cursor + 2], native.mapping[cursor + 3]
                self.neutral[abs(right)] = int(right > 0)
                self.neutral[abs(helper)] = int(helper > 0)
                source = native.mapping[abs(lit)] * (1 if lit > 0 else -1)
                if abs(source) in free:
                    markers[abs(source)][source > 0].append((right, helper))
                cursor += 3
                if native.decorated:
                    cursor += 1
                    decoration = native.mapping[cursor]
                    self.neutral[abs(decoration)] = int(decoration > 0)
            cursor += 1  # The closing pad costs one when all path rails equal the anchor.
        self.groups = groups
        self.omitted = []
        self.ports = {}
        for sites in groups:
            mixed = [v for v in sites if len(markers[v]) != 1]
            if len(mixed) > 1:
                raise ValueError("the base requires at least 29 pure sites per bundle")
            omit = mixed[0] if mixed else sites[-1]
            self.omitted.append(omit)
            for v in sites:
                if v != omit:
                    (satisfying, occurrences), = markers[v].items()
                    self.neutral[v] = int(satisfying)
                    self.ports[v] = occurrences
        self.width = min(len(ports) for ports in self.ports.values()).bit_length()
        self.offset = len(native.source)

    def read(self, score):
        flip = set()
        sites = sorted(self.ports)
        for start in range(0, len(sites), self.width):
            batch = sites[start:start + self.width]
            word = self.neutral.copy()
            for j, v in enumerate(batch):
                for right, helper in self.ports[v][:1 << j]:
                    word[abs(right)] = int(right < 0)
                    word[abs(helper)] = int(helper < 0)
            reply = score(word) - self.offset
            if type(reply) is not int or not 0 <= reply < 1 << len(batch):
                raise ValueError("the numerical answer is outside the registered probe range")
            flip.update(v for j, v in enumerate(batch) if (reply >> j) & 1)
        return complete_even(flip, self.groups, self.omitted)
