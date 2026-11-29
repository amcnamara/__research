"""Construct a planar signed matching source whose observed face can contain an isolated SAT word."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import count
from math import prod

from equality_of_recoded_physical_measurement_replies import collision_word
from input_pivots_for_projective_witness_tensors import independent_indices
from physical_gibbs_comparisons_on_signed_matching_sources import checked_queries, checksum, exact_one_rows
from reprinting_ordinary_loss_at_binary_rank import proper_rows
from sound_difference_certificates_for_related_gibbs_queries import residue_indicator
from weak_numerical_lists_for_isolated_sat_measurements import isolated_formula


def zero_port(z, x, y, c, d):
    """The three signed exact-one scopes force all five names to zero."""
    return ((-z, x, y), (-x, c, d), (-y, c, d))


def matching_track(sizes):
    """Each route through a ladder crosses exactly one rung. A single return closes all layers."""
    vertices = count()
    arcs, layers, connectors, rungs = [], [], [], {}

    def arc(u, v):
        arcs.append((u, v))
        return len(arcs) - 1

    previous = None
    for layer, size in enumerate(sizes):
        top = [next(vertices) for _ in range(size)]
        bottom = [next(vertices) for _ in range(size)]
        if previous is None:
            start = top[0]
        else:
            connectors.append(arc(previous, top[0]))
        upper = [arc(u, v) for u, v in zip(top, top[1:])]
        lower = [arc(u, v) for u, v in zip(bottom, bottom[1:])]
        choices = []
        for j in range(size):
            crossing = arc(top[j], bottom[j])
            rungs[layer, j] = crossing
            choices.append(tuple(upper[:j] + [crossing] + lower[j:]))
        layers.append(tuple(choices))
        previous = bottom[-1]
    back = arc(previous, start)
    connectors.append(back)
    return next(vertices), tuple(arcs), tuple(layers), tuple(connectors), rungs


def expand_observed_arcs(vertices, arcs, equations, repeats):
    """Give every incidence an odd, private block of serial arcs in its original route."""
    uses = Counter(edge for row in equations for edge in row)
    incoming, outgoing = [[] for _ in range(vertices)], [[] for _ in range(vertices)]
    names = count(1)
    arc_names, starts = [], []
    for index, (u, v) in enumerate(arcs):
        amount = max(1, repeats * uses[index])
        middle = list(range(len(incoming), len(incoming) + amount - 1))
        incoming.extend([] for _ in middle)
        outgoing.extend([] for _ in middle)
        chain = (u, *middle, v)
        sites = tuple(next(names) for _ in range(amount))
        for a, b, site in zip(chain[:-1], chain[1:], sites, strict=True):
            outgoing[a].append(site)
            incoming[b].append(site)
        arc_names.append(sites)
        starts.append(chain[:-1])

    used = Counter()
    observed = []
    for row in equations:
        positions = []
        for edge in row:
            lo = repeats * used[edge]
            positions.extend(arc_names[edge][lo:lo + repeats])
            used[edge] += 1
        observed.append(tuple(positions))

    scopes = []
    identities = tuple(next(names) for _ in incoming)
    for identity, ins, outs in zip(identities, incoming, outgoing, strict=True):
        for ports in (ins, outs):
            scope = (identity, *ports)
            if len(scope) == 2:
                z, x, y, c, d = (next(names) for _ in range(5))
                scopes.extend(zero_port(z, x, y, c, d))
                scope += (z,)
            if len(scope) != 3:
                raise ValueError("every transition vertex needs one or two choices in each direction")
            scopes.append(scope)
    return next(names) - 1, tuple(scopes), identities, arc_names, starts, tuple(observed)


def mask(sites):
    return sum(1 << (v - 1) for v in sites)


@dataclass(frozen=True)
class PinnedRoutes:
    fallback: bool
    options: tuple

    def count(self):
        return int(self.fallback) + prod(map(len, self.options))

    def draw(self, source, rng):
        total = self.count()
        if not total:
            raise ValueError("the supplied pins have no matching")
        if self.fallback and rng.randrange(total) == 0:
            return source.fallback
        return source.path_word(tuple(rng.choice(group) for group in self.options))


class HiddenMatchingFace:
    def __init__(self, rows, variables, *, hash_rows=(), pads=0, repeats=1):
        self.old, self.variables = proper_rows(rows, variables)
        variables = self.variables
        if not self.old or type(pads) is not int or pads < 0:
            raise ValueError("use a nonempty proper formula and a nonnegative number of padding choices")
        if type(repeats) is not int or repeats < 1 or repeats % 2 != 1:
            raise ValueError("each observed incidence needs a positive odd serial length")
        self.repeats = repeats
        self.pads = pads
        patterns = []
        for row in self.old:
            forbidden = sum(int(lit < 0) << j for j, lit in enumerate(row))
            patterns.append(tuple(w for w in range(8) if w != forbidden))
        self.patterns = tuple(patterns)
        sizes = [2] * variables + [7] * len(self.old) + [2] * pads
        vertices, arcs, layers, connectors, rungs = matching_track(sizes)
        equations = []
        for i, (row, options) in enumerate(zip(self.old, self.patterns, strict=True)):
            for j, lit in enumerate(row):
                master = rungs[abs(lit) - 1, 1]
                markers = [rungs[variables + i, k] for k, w in enumerate(options) if w >> j & 1]
                equations.append((master, *markers))
        self.hash_rows = tuple(hash_rows)
        for row, rhs in self.hash_rows:
            if type(row) is not int or not 0 <= row < 1 << variables or rhs not in (0, 1):
                raise ValueError("invalid affine observation on the original input")
            edges = [rungs[i, 1] for i in range(variables) if row >> i & 1]
            if rhs:
                edges.append(connectors[-1])
            if edges:
                equations.append(tuple(edges))
        (self.width, self.scopes, identities, arc_names, starts,
         self.observed) = expand_observed_arcs(vertices, arcs, equations, repeats)
        self.observations = tuple(map(mask, self.observed))
        self.return_site = arc_names[connectors[-1]][0]
        self.read_sites = tuple(arc_names[rungs[i, 1]][0] for i in range(variables))
        self.fallback = mask(identities)
        change = [mask(sites) | mask(identities[v] for v in chain)
                  for sites, chain in zip(arc_names, starts, strict=True)]
        self.common = self.fallback
        for edge in connectors:
            self.common ^= change[edge]
        self.deltas = tuple(tuple(sum(change[a] for a in route) for route in layer) for layer in layers)
        self.base_count = 1 + prod(sizes)

    def clauses(self):
        for scope in self.scopes:
            yield from exact_one_rows(scope)

    def observed_formula(self):
        return isolated_formula(self.clauses(), self.width, self.observations, (0,) * len(self.observed))

    def bases(self):
        distance = min(map(len, self.observed))
        return tuple(mask(row[i] for row in self.observed) for i in range(distance))

    def dense_pair(self):
        fixed = sum(self.observations) | (1 << self.width)
        return fixed, fixed ^ (1 << (self.return_site - 1))

    def path_word(self, choices):
        word = self.common
        for layer, option in zip(self.deltas, choices, strict=True):
            if not 0 <= option < len(layer):
                raise ValueError("unknown path choice")
            word ^= layer[option]
        return word

    def lift(self, original, padding=0):
        if not 0 <= original < 1 << self.variables or not 0 <= padding < 1 << self.pads:
            raise ValueError("word outside the stated variables")
        choices = [(original >> i) & 1 for i in range(self.variables)]
        for row, allowed in zip(self.old, self.patterns, strict=True):
            local = sum(((original >> (abs(lit) - 1)) & 1) << i for i, lit in enumerate(row))
            if local not in allowed:
                raise ValueError("the old word fails the original clause")
            choices.append(allowed.index(local))
        choices.extend((padding >> j) & 1 for j in range(self.pads))
        return self.path_word(choices)

    def verify(self, old_word):
        try:
            native = self.lift(old_word)
        except ValueError:
            return False
        return all((native & row).bit_count() % 2 == 0 for row in self.observations)

    def face_pins(self, isolated):
        """Pins from a supplied isolated old word, or the known inactive singleton."""
        varying = 0
        if isolated is not None:
            if not self.verify(isolated):
                raise ValueError("the proposed active word fails the old verifier or its evidence")
            reference = self.lift(isolated)
            varying = self.fallback ^ reference
            for j in range(self.pads):
                varying |= reference ^ self.lift(isolated, 1 << j)
        pins = ((1 << self.width) - 1) ^ varying
        return pins, self.fallback & pins

    def pinned_routes(self, pins, values):
        """Compute the exact count and sampler from supplied raw coordinate pins."""
        if not 0 <= pins < 1 << self.width or values & ~pins:
            raise ValueError("pin values must be supported on the named raw coordinates")
        fallback = not ((self.fallback ^ values) & pins)
        first = self.path_word((0,) * len(self.deltas))
        fixed = pins
        options = []
        for layer in self.deltas:
            varying = 0
            for change in layer:
                varying |= change ^ layer[0]
            local = pins & varying
            fixed &= ~varying
            options.append(tuple(j for j, change in enumerate(layer)
                                 if not ((first ^ change ^ layer[0] ^ values) & local)))
        if (first ^ values) & fixed:
            options[0] = ()
        return PinnedRoutes(fallback, tuple(options))

    def pinned_residues(self, pins, values, matrix, signs, offset):
        """Find an actual word of every attained trit on the supplied face, at any query width."""
        (matrix,), signs = checked_queries(self.width, (matrix,), signs, offset)
        routes = self.pinned_routes(pins, values)
        found = {}
        if routes.fallback:
            found[checksum(self.fallback, self.width, matrix, signs, offset)] = self.fallback
        if not all(routes.options):
            return found
        slopes = tuple(row % (1 << self.width) for row in matrix)
        constants = tuple(row >> self.width for row in matrix)
        characters = sorted(set().union(*(residue_indicator(slopes, constants, signs, offset, t)
                                          for t in range(3))))
        prefixes = [self.common]
        for deltas, options in zip(self.deltas, routes.options, strict=True):
            children = [prefix ^ deltas[j] for prefix in prefixes for j in options]
            vectors = ([2 if (w & c).bit_count() % 2 else 1 for c in characters] for w in children)
            prefixes = [children[j] for j in independent_indices(vectors, 3)]
        for word in prefixes:
            found[checksum(word, self.width, matrix, signs, offset)] = word
        return found


def ordinary_parity_query(variables, fallback, target, pair, rng):
    """Condition an informative ordinary width-one query on its effective Boolean direction."""
    sign, offset = rng.choice((1, 2)), rng.randrange(3)
    high_parity = int((offset + sign) % 3 > offset)
    if pair:
        flags = rng.choice(((1, 0), (0, 1), (1, 1)))
        other = rng.getrandbits(variables)
        if flags == (1, 1):
            slopes = (other, other ^ target)
        elif flags == (1, 0):
            slopes = (target, other)
        else:
            slopes = (other, target)
    else:
        flags, slopes = (1,), (target,)
    records = []
    for slope, high in zip(slopes, flags, strict=True):
        desired = high_parity ^ (1 - high)
        affine = desired ^ ((slope & fallback).bit_count() % 2)
        records.append(slope | affine << variables)
    return tuple(records), sign, offset, sum(flags) % 2


def read_isolated_path(source, reports, rng, correlation, *, pair):
    """Decode a callable numerical-category or inequality estimator and verify the old witness."""
    correlation = Fraction(correlation)
    if not 0 < correlation <= 1:
        raise ValueError("a certified positive conditional parity correlation is required")

    def evaluate(direction):
        records, sign, offset, baseline = ordinary_parity_query(
            source.width, source.fallback, direction, pair, rng)
        observed = reports(records, sign, offset)
        if pair:
            bit = int(bool(observed))
        else:
            bit = int(observed == max(offset, (offset + sign) % 3))
        return 1 - 2 * (bit ^ baseline)

    def collision(t):
        test = mask(site for j, site in enumerate(source.read_sites) if t >> j & 1)
        left = rng.getrandbits(source.width)
        return evaluate(left) * evaluate(left ^ test)

    def verify(bits):
        return source.verify(sum(v << j for j, v in enumerate(bits)))

    return collision_word(source.variables, collision, correlation**2, verify, rng)


def verified_from_hidden_faces(rows, variables, make_reports, rng, accuracy, *, pair, repeats=1, trials=None):
    """Isolate one old word and return a checked SAT assignment using fresh callable Gibbs reports."""
    rows, variables = proper_rows(rows, variables)
    accuracy = Fraction(accuracy)
    informative = Fraction(3, 8) if pair else Fraction(1, 2)
    correlation = 1 - 2 * (1 - accuracy) / informative
    if not 0 < correlation <= 1:
        raise ValueError("the ordinary accuracy must exceed the fallback threshold")
    count_trials = 16 * (variables + 1) if trials is None else trials
    if type(count_trials) is not int or count_trials < 0:
        raise ValueError("the trial count must be a nonnegative integer")
    if not rows:
        return (0,) * variables
    for _ in range(count_trials):
        count_rows = rng.randrange(1, variables + 2)
        observations = tuple((rng.getrandbits(variables), rng.randrange(2)) for _ in range(count_rows))
        source = HiddenMatchingFace(rows, variables, hash_rows=observations, repeats=repeats)
        candidate = read_isolated_path(source, make_reports(source), rng, correlation, pair=pair)
        if candidate is not None:
            return candidate
    return None
