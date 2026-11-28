"""Perfect full sampling for hard disjoint parity tables with a crossing positive round."""

from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod
from random import SystemRandom

from disjoint_xor_parity_blocks import DisjointParityStage
from joint_positive_path_heat_bath import JointPositivePath
from known_parent_xor_gas import BITS
from passive_packet_perfect_sample import weighted_index
from physical_xor_parent_law import decode_gate_body


def coordinate_lines(radices):
    """Indices sharing every other block in the enumeration order of itertools.product."""
    size, stride = prod(radices), 1
    for count in reversed(radices):
        span = count*stride
        for base in range(0, size, span):
            for offset in range(stride):
                yield tuple(range(base+offset, base+span, stride))
        stride = span


def endpoint_weights(weights, radices, steps):
    """Exact integer weights of the random-block heat bath from the uniform product start."""
    if len(weights) != prod(radices) or not radices or min(weights) <= 0 or steps < 0:
        raise ValueError("invalid product domain or endpoint parameters")
    divisor = gcd(*weights)
    weights = [w//divisor for w in weights]
    lines = [(line, sum(weights[i] for i in line)) for line in coordinate_lines(radices)]
    common = lcm(*(total for _, total in lines))
    kernel = [(line, [weights[i]*(common//total) for i in line]) for line, total in lines]
    vector = [1]*len(weights)
    for _ in range(steps):
        following = [0]*len(weights)
        for line, entries in kernel:
            mass = sum(vector[i] for i in line)
            for i, entry in zip(line, entries):
                following[i] += mass*entry
        vector = following
    return vector


def residual_weights(weights, endpoint, rare_bits):
    total, final_total = sum(weights), sum(endpoint)
    scale = 1 << rare_bits
    result = [scale*w*final_total-(scale-1)*a*total for w, a in zip(weights, endpoint)]
    if min(result) < 0 or sum(result) != total*final_total:
        raise ValueError("the supplied horizon does not give a positive correction")
    return result


def two_block_draw(fixed, domains, masks, update, rng):
    """Compose independent past heat-bath sweeps until all initial states agree."""
    image = {fixed | a | b: fixed | a | b for a, b in product(*domains)}
    while len(set(image.values())) != 1:
        first = {b: update(fixed | b, 0, rng) & masks[0] for b in domains[1]}
        second = {a: update(fixed | a, 1, rng) & masks[1] for a in domains[0]}
        following = {}
        for word in image:
            a = first[word & masks[1]]
            following[word] = image[fixed | a | second[a]]
        image = following
    return next(iter(image.values()))


def perfect_block_word(fixed, domains, masks, bit_precision, boolean_sites, update, exact_mass, rng,
                       mixing_multiplier=10):
    """Each domain entry specifies bits on its own disjoint mask."""
    count = len(domains)
    if not count:
        return fixed
    if count == 1:
        return update(fixed, 0, rng)
    if count == 2:
        return two_block_draw(fixed, domains, masks, update, rng)
    support_bits = sum((len(domain)-1).bit_length() for domain in domains)
    rare_bits = boolean_sites+max(12*count, 4*support_bits)+10
    steps = mixing_multiplier*count*(count*bit_precision+rare_bits+(count-1).bit_length()+2)
    if not rng.getrandbits(rare_bits):
        words = [fixed | sum(values) for values in product(*domains)]
        weights = [exact_mass(word) for word in words]
        endpoint = endpoint_weights(weights, tuple(map(len, domains)), steps)
        return words[weighted_index(residual_weights(weights, endpoint, rare_bits), rng)]
    word = fixed | sum(rng.choice(domain) for domain in domains)
    for _ in range(steps):
        i = rng.randrange(count)
        word = update(word & ~masks[i], i, rng)
    return word


class HardRoundPath(JointPositivePath):
    mixing_multiplier = 10

    def __init__(self, body, hard, crossing, eta, copies=24):
        if not F(3, 4) <= F(eta) <= 1:
            raise ValueError("the crossing failure weight must be in [3/4, 1]")
        super().__init__(body, (crossing, ()), eta, copies)
        layer = DisjointParityStage(body.stage, hard, copies)
        if any(len(block) > 3 for block in layer.blocks):
            raise ValueError("a hard block may have at most three edges")
        index = {edge: i for i, edge in enumerate(self.edges)}
        self.blocks = tuple(tuple(index[tuple(sorted(body.stage.reads[gs[0]]))] for gs in block)
                            for block in layer.blocks)
        self.patterns = layer.patterns

    def integer_mass(self, word):
        if not 0 <= word < 1 << len(self.edges) or any(
            tuple((word >> i) & 1 for i in sites) not in patterns
            for sites, patterns in zip(self.blocks, self.patterns)
        ):
            return 0
        eta = self.rounds.eta
        failures = self.rounds.failures(word)
        common_weight = eta.numerator**failures*eta.denominator**(len(self.rounds.tables)-failures)
        return self.individual(word).exact_count()*common_weight

    def exact_mass(self, word):
        return F(self.integer_mass(word), self.rounds.eta.denominator**len(self.rounds.tables))

    def draw_parities(self, rng=None, pins=None):
        rng = SystemRandom() if rng is None else rng
        pins = {} if pins is None else dict(pins)
        if any(i not in range(len(self.edges)) or bit not in BITS for i, bit in pins.items()):
            raise ValueError("invalid path parity pin")
        fixed, domains, masks, active = 0, [], [], []
        for sites, patterns in zip(self.blocks, self.patterns):
            allowed = tuple(z for z in patterns if all(i not in pins or pins[i] == b for i, b in zip(sites, z)))
            if not allowed:
                raise ValueError("the pins exclude every allowed hard pattern")
            values = tuple(sum(b << i for i, b in zip(sites, z)) for z in allowed)
            if len(values) == 1:
                fixed |= values[0]
            else:
                domains.append(values)
                masks.append(sum(1 << i for i in sites))
                active.append((sites, allowed))

        def update(exterior, i, source):
            sites, allowed = active[i]
            return self._block_draw(exterior, sites, allowed)(source)

        width = max((len(sites) for sites, _ in active), default=1)
        return perfect_block_word(fixed, domains, masks, width*self.bit_precision, self.boolean_sites,
                                  update, self.integer_mass, rng, self.mixing_multiplier)


def from_hard_crossing_clauses(clauses, spacer, demand_after, hard, crossing, eta, parent_pins=None, demand_step=None):
    """Decode both table rounds from their ordered pairs of printed parent identifiers."""
    body = decode_gate_body(clauses, spacer, demand_after, parent_pins, demand_step)
    index = {v: i for i, v in enumerate(body.parent_ids)}
    layers = [[(tuple(tuple(index[v] for v in e) for e in edges), entries) for edges, entries in layer]
              for layer in (hard, crossing)]
    return HardRoundPath(body, *layers, eta)
