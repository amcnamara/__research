"""Coherent cold-start witnesses and a single exact parity refresh on the positive path."""

from fractions import Fraction as F
from random import SystemRandom

from joint_positive_path_heat_bath import WeightedParityBlock
from soft_matching_expander_first_edge import Encoder, guard
from soft_matching_first_path_parity import sources
from two_positive_rounds_on_expander_copies import signed_clouds
from xor_output_parity_path import ParityPath, ParityStage


def decoding_exponent(repetitions):
    """eta=2**(-exponent) lies in the original strength-dependent decoding range."""
    if repetitions < 1:
        raise ValueError("expected positive body repetition")
    return 1563*(20+24*(2+(repetitions+999)//1000))


def corner_witnesses(r):
    if r < 1:
        raise ValueError("the source needs a positive block count")
    old = sources(4*r, False)
    clauses, switch = guard(old)
    encoder = Encoder(clauses)
    wrong = {v: 0 for v in encoder.clouds}
    correct = wrong | {switch: 1}
    for j, (first, _, _) in enumerate(old):
        correct[switch+1+j] = int(first > 0)
    pads = [(0, 0)]*((encoder.length-encoder.padding)//4)

    def coherent(assignment):
        phases = {v: [assignment[v]]*cloud.size for v, cloud in encoder.clouds.items()}
        return encoder.word(phases, [0]*len(clauses), pads)

    return old, encoder, switch, signed_clouds(encoder), coherent(wrong), coherent(correct)


def shell_exponent(width, initial_ones, switch_size, edit_budget=0):
    """Upper base-two log probability at one time using L >= 2**88."""
    shell = switch_size//2-edit_budget
    if shell < 0 or 24*shell < initial_ones:
        raise ValueError("the L exponent must be nonpositive for this numerical bound")
    return width-20*shell+88*(initial_ones-24*shell)


class SignedRound:
    """A disjoint printed round on an even list, followed by the consecutive matching."""

    def __init__(self, width, tables):
        if width < 2 or width % 2:
            raise ValueError("the consecutive matching requires a positive even width")
        self.width = width
        self.tables = [(tuple(sites), frozenset(allowed)) for sites, allowed in tables]
        self.at = [None]*width
        for sites, allowed in self.tables:
            if not 1 <= len(sites) <= 3 or any(x not in range(1 << len(sites)) for x in allowed):
                raise ValueError("invalid local affine table")
            for i, site in enumerate(sites):
                if site not in range(width) or self.at[site] is not None:
                    raise ValueError("the first-round scopes must be disjoint valid positions")
                self.at[site] = sites, allowed, i

    def local_costs(self, word, site):
        """Counts of incident violations at the two possible replacement values."""
        mate = word[site ^ 1]
        costs = [int(mate != 0), int(mate != 1)]
        table = self.at[site]
        if table is not None:
            sites, allowed, j = table
            base = sum(word[v] << i for i, v in enumerate(sites) if i != j)
            for bit in (0, 1):
                costs[bit] += (base | (bit << j)) not in allowed
        return tuple(costs)


class PhysicalParityScan:
    """Single-site exact transitions at any positive fixed penalty, in supplied edge order."""

    def __init__(self, body, edges, tables, eta, copies=24):
        self.body, self.copies = body, copies
        self.edges = tuple(tuple(sorted(edge)) for edge in edges)
        raw = ParityStage(body.stage, {}, copies)
        existing = [tuple(raw.scopes[i]) for i in range(len(raw.edge_groups))]
        if sorted(self.edges) != sorted(existing):
            raise ValueError("the supplied ordering must contain every decoded path edge once")
        self.round = SignedRound(len(self.edges), tables)
        self.eta = F(eta)
        if not 0 < self.eta <= 1:
            raise ValueError("the failed-table weight must be in (0,1]")

    def site_stage(self, word, site):
        if len(word) != len(self.edges) or site not in range(len(word)) or any(bit not in (0, 1) for bit in word):
            raise ValueError("expected a full Boolean parity word and a valid site")
        costs = self.round.local_costs(word, site)
        weights = {(bit,): self.eta**(cost-min(costs)) for bit, cost in enumerate(costs)}
        encoded = sum(bit << i for i, bit in enumerate(word))
        return WeightedParityBlock(self.body.stage, self.edges, encoded, (site,), weights, self.copies)

    def step(self, word, rng=None):
        rng = SystemRandom() if rng is None else rng
        site = rng.randrange(len(self.edges))
        st = self.site_stage(word, site)
        _, outputs = st.prepare_joint_sampler()(rng)
        groups, = st.blocks[0]
        word[site] = sum(outputs[g] for g in groups) % 2
        return site

    def complete(self, word, rng=None):
        if len(word) != len(self.edges) or any(bit not in (0, 1) for bit in word):
            raise ValueError("expected a full Boolean parity word")
        st = ParityStage(self.body.stage, dict(zip(self.edges, word)), self.copies)
        return ParityPath(self.body, st).prepare_sampler()(rng)
