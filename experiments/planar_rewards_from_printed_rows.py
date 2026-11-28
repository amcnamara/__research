"""Recover signed rewards from literal native letters and sum their pinned planar sectors."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil

from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, chart_remainder


def control(ring, row):
    """Decode one of the 504 work controls at a parity site using native variable names."""
    if len(row) == 2:
        copy = -row[1]-ring.sites-2
        if 0 <= copy < 24*ring.sites and row == ring.row(21*copy*ring.repeats):
            return copy//24, 21*(copy%24)
    if len(row) == 3:
        gate_start = ring.raw+ring.selectors+1
        gates = [abs(v)-gate_start for v in row if 0 <= abs(v)-gate_start < 96*ring.sites]
        if len(gates) == 1:
            copy, setting = divmod(gates[0], 4)
            for line in range(5):
                label = 21*copy+1+5*setting+line
                if ring.row(label*ring.repeats) == row:
                    return divmod(label, CONTROLS)
    return None


def read_groups(ring, row_at, verify_word=False):
    """Use random access under the canonical one-round layout promise, or check the full word."""
    pairs, unary, used = [], [], set()
    position = 0
    while position+3 < 2*ring.work:
        first = control(ring, row_at(position))
        second = control(ring, row_at(position+1))
        if second is None:
            break
        if first is None or first[1] or second[1]:
            raise ValueError("unexpected start of a complete control group")
        i, j = first[0], second[0]
        if ring.repeats < (2 if i == j else CONTROLS):
            raise ValueError("insufficient control repetitions")
        if i in used or j in used or (i != j and unary):
            raise ValueError("expected fresh crossed sites before all unary groups")
        used.update((i, j))
        blocks = CONTROLS if i == j else CONTROLS**2
        end = position+4*blocks
        if end > 2*ring.work:
            raise ValueError("incomplete control group")
        for offset in (position, end-4):
            if any(row_at(offset+2+d) != ring.row(ring.work+offset//2+d) for d in (0, 1)):
                raise ValueError("missing native equality buffers")
        if (control(ring, row_at(end-4)), control(ring, row_at(end-3))) != (
                (i, CONTROLS-1), (j, CONTROLS-1)):
            raise ValueError("incorrect last native control pair")
        if i == j:
            unary.append(i)
        else:
            pairs.append((i, j))
        position = end
    if row_at(ring.total-2) != ring.row(ring.total-1):
        raise ValueError("missing final demanded probe")
    if verify_word:
        inferred = ring.layout(pairs, unary)
        for j in range(ring.total):
            if row_at(j) != ring.row(inferred.original(j)):
                raise ValueError(f"unexpected native letter at position {j}")
    return pairs, unary


def matching(sites, layer, tables):
    mates = {}
    for (u, v), table in layer:
        if (table not in tables or u == v or min(u, v) < 0 or max(u, v) >= sites
                or u in mates or v in mates):
            raise ValueError("invalid perfect matching of physical parities")
        mates[u], mates[v] = v, u
    if len(mates) != sites:
        raise ValueError("incomplete matching")
    return mates


@dataclass
class Rewards:
    bits: int
    pairs: Counter
    unary: Counter

    def scores(self, word):
        pair_score = sum(n for (a, b, sign), n in self.pairs.items() if (word[a]^word[b]) == sign)
        unary_score = sum(n for (a, sign), n in self.unary.items() if word[a] == sign)
        return pair_score, unary_score


def opposed_cycle_coordinates(sites, first, last):
    """Express each parity as its alternating-cycle orientation plus a fixed bit."""
    mates = matching(sites, first, {6})
    later = matching(sites, last, {6, 14})
    orientations = {}
    bits = 0
    for i in range(sites):
        if i in orientations:
            continue
        orientations[i] = bits, 0
        pending = [i]
        while pending:
            v = pending.pop()
            next_value = bits, 1-orientations[v][1]
            for w in (mates[v], later[v]):
                if w in orientations:
                    if orientations[w] != next_value:
                        raise ValueError("inconsistent opposed cycle")
                else:
                    orientations[w] = next_value
                    pending.append(w)
        bits += 1
    return mates, orientations, bits


def recover(sites, first, last, groups):
    mates, orientations, bits = opposed_cycle_coordinates(sites, first, last)
    pairs, unary = Counter(), Counter()
    raw, singles = groups
    crosses = {tuple(sorted(e)) for e in raw}
    ends = [v for edge in raw for v in edge] + list(singles)
    if len(ends) != len(set(ends)) or not set(ends) <= orientations.keys():
        raise ValueError("each switch requires a distinct physical site")
    for a, b in crosses:
        opposite = tuple(sorted((mates[a], mates[b])))
        if opposite == (a, b) or opposite not in crosses:
            raise ValueError("each crossed pair requires the cross of its two mates")
        if (a, b) < opposite:
            x, left = orientations[a]
            y, right = orientations[b]
            pairs[min(x, y), max(x, y), left^right] += 1
    used = set(ends)
    for a in singles:
        if mates[a] in used:
            raise ValueError("a grouped unary rail needs an ordinary complementary mate")
        x, offset = orientations[a]
        unary[x, 1-offset] += 1
    return Rewards(bits, pairs, unary)


class PlanarSectors:
    """Use dual even joins to evaluate exact rational weights in each readout sector."""
    def __init__(self, rewards, first=0):
        import networkx as nx
        from planar_cold_clause_partition import planar_augmentation

        self.rewards = rewards
        self.anchor = rewards.bits
        self.pin = first, self.anchor
        graph = nx.Graph()
        graph.add_nodes_from(range(rewards.bits+1))
        if first not in range(rewards.bits):
            raise ValueError("unknown reported cycle")
        graph.add_edge(*self.pin)
        graph.add_edges_from((a, b) for a, b, _ in rewards.pairs if a != b)
        graph.add_edges_from((a, self.anchor) for a, _ in rewards.unary)
        self.parts = []
        for ids in nx.connected_components(graph):
            edges = graph.subgraph(ids).edges()
            support = {tuple(sorted(e)) for e in edges}
            order, dual, _ = planar_augmentation(support)
            clamps = order.index(self.pin) if self.pin in support else None
            self.parts.append((order, dual, clamps, 1 if self.anchor in ids else 2))

    def mass(self, sector, q, h):
        if sector not in (0, 1) or min(q, h) <= 0:
            raise ValueError("expected a binary sector and positive rational reward weights")
        weights = {}
        total = F(1)
        for (a, b, sign), count in self.rewards.pairs.items():
            if a == b:
                if not sign:
                    total *= q**count
            else:
                weights.setdefault((a, b), [1, 1])[sign] *= q**count
        for (a, sign), count in self.rewards.unary.items():
            weights.setdefault((a, self.anchor), [1, 1])[sign] *= h**count
        for order, dual, clamp, lifts in self.parts:
            fields = [weights.get(edge, (1, 1)) for edge in order]
            pins = {} if clamp is None else {clamp: sector}
            if dual is not None:
                value = dual.mass(fields, pins)
            elif fields:
                value = sum(fields[0]) if not pins else fields[0][sector]
            else:
                value = 1
            total *= lifts*value
        return total

    def cut_capacity(self, gamma):
        import networkx as nx

        graph = nx.Graph()
        graph.add_nodes_from(range(self.rewards.bits+1))
        differences = Counter()
        for (a, b, sign), count in self.rewards.pairs.items():
            if a != b:
                differences[a, b] += (1 if sign else -1)*count*gamma**2
        for (a, sign), count in self.rewards.unary.items():
            differences[a, self.anchor] += (1 if sign else -1)*count*gamma
        for (a, b), weight in differences.items():
            graph.add_edge(a, b, capacity=abs(weight))
        return nx.minimum_cut_value(graph, *self.pin)


def dyadic(x, bits, up=False):
    denom = 1 << bits
    if up:
        return F(-((-x.numerator*denom)//x.denominator), denom)
    return F((x.numerator*denom)//x.denominator, denom)


def gamma_bounds(repeats, phase, bits):
    """Directed fixed-point powering and a cancellation-free geometric sum."""
    if phase not in (0, 1) or repeats < 1 or bits < 8:
        raise ValueError("invalid phase, repetition, or precision")
    base = F(2559, 2560)
    low = high = F(1)
    for digit in bin(repeats)[2:]:
        factor = base if digit == '1' else 1
        low = dyadic(low*low*factor, bits)
        high = min(F(1), dyadic(high*high*factor, bits, True))
    def values(lam):
        p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
        logarithmic = ((1-lam) if phase else 1)/(1+lam)
        return 1-2*p, logarithmic
    t0, r0 = values(high)
    t1, r1 = values(low)
    if t0 <= 0:
        raise ValueError("need a colder work repetition or higher precision")
    lower = 48*r0*t0**23/sum(t1**j for j in range(48))
    upper = 48*r1*t1**23/sum(t0**j for j in range(48))
    return dyadic(lower, bits), dyadic(upper, bits, True)


def exp_bounds(x, bits):
    """Positive Taylor enclosures for a small nonnegative physical interaction."""
    x = F(x)
    if not 0 <= x <= F(1, 2) or bits < 1:
        raise ValueError("expected an exponent between zero and one half")
    term = total = F(1)
    j = 0
    while True:
        j += 1
        term *= x/j
        if 2*term < F(1, 1 << bits):
            return dyadic(total, bits), dyadic(total+2*term, bits, True)
        total += term


def phase_masses(planar, repeats, theta, phase, bits):
    low, high = gamma_bounds(repeats, phase, bits)
    g = GAIN*theta
    q0 = exp_bounds(g*low**2, bits)[0]
    q1 = exp_bounds(g*high**2, bits)[1]
    h0 = exp_bounds(g*low, bits)[0]
    h1 = exp_bounds(g*high, bits)[1]
    return [(planar.mass(s, q0, h0), planar.mass(s, q1, h1)) for s in (0, 1)]


def physical_odds(ring, row_at, first, last, spacer, *, bits=None, verify_word=False):
    """Enclose first-parity odds P(1)/P(0) on the original admissible printed family."""
    if (2559**ring.repeats << 96) > 2560**ring.repeats:
        raise ValueError("the physical bound requires lambda at most 2^-96")
    theta, zeta, error = chart_remainder(ring.repeats, ring.coupling, spacer)
    if zeta > F(1, 16):
        raise ValueError("the fixed-word remainder bound is unavailable at these strengths")
    groups = read_groups(ring, row_at, verify_word=verify_word)
    planar = PlanarSectors(recover(ring.sites, first, last, groups))
    if bits is None:
        bits = (GAIN*theta).denominator.bit_length()+ring.sites.bit_length()+24
    remaining = ring.sites*error+F(4, 1 << min(ring.selectors, bits+4))
    pieces = max(1, ceil(2*remaining))
    penalty = exp_bounds(remaining/pieces, bits+pieces.bit_length()+2)[1]**pieces
    bounds = []
    for phase in (0, 1):
        (a0, b0), (a1, b1) = phase_masses(planar, ring.repeats, theta, phase, bits)
        bounds.append((a1/(b0*penalty), b1*penalty/a0))
    return min(low for low, _ in bounds), max(high for _, high in bounds)
