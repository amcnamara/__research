"""Exactly scored one-circuit marked-orientation proposal with an internal fallback."""

from fractions import Fraction as F
from itertools import groupby
from random import SystemRandom

from broadcasting_marker_orientations_on_the_native_cycle import MarkerBroadcastCycle


def success_probability(k, spacing, id_space=None, *, elect=False):
    """Probability of the marker geometry alone, before testing thermal parity."""
    program = MarkerBroadcastCycle(k, spacing)
    colors = 1 << len(program.identifier) if id_space is None else id_space
    if not isinstance(colors, int) or colors < 1:
        raise ValueError("expected a positive integer identifier alphabet")
    gaps = [1] + [0]*k
    distinct = F(1)
    mass = F(0)
    for h in range(1, min(program.hops, colors)+1):
        # Append one gap in [1, window] to a composition rooted at the named leader.
        following = [0]*(k+1)
        running = 0
        for total in range(1, k+1):
            running += gaps[total-1]
            if total > program.window:
                running -= gaps[total-program.window-1]
            following[total] = running
        gaps = following
        distinct *= F(colors-h+1, colors)
        rooted = F(k*gaps[k], h) if elect else gaps[k]
        mass += rooted * (spacing-1)**(k-h) * distinct
    if elect:
        return mass / spacing**k
    one_leader = F(k-1, k)**(k-1)
    return one_leader * mass / spacing**(k-1)


class CertifiedToken(MarkerBroadcastCycle):
    """Reversible logical token circuit including a replicated validity bit."""

    def __init__(self, k, spacing, *, elect=False):
        super().__init__(k, spacing)
        self.elect = elect
        self.conflict_time = self.bank("collision_time", self.bits+1)
        self.names += (*self.conflict_time, "conflict", "unique_leader", "within_cap",
                       "local_good", "all_good", "odd_difference", "accept", "report")
        self.minimum = self.bank("elected_id", len(self.identifier)) if elect else ()
        self.names += self.minimum

    def initial(self, candidates, leaders, values, differences, ids):
        if self.elect and leaders:
            raise ValueError("election requires a clean leader register")
        return super().initial(candidates, leaders, values, differences, ids)

    def successful(self, candidates, leaders, differences, ids):
        if self.elect:
            sites = [i for i in range(self.k) if (candidates >> i) & 1]
            if leaders or not sites:
                return False
            least = min(ids[i] for i in sites)
            leaders = sum(1 << i for i in sites if ids[i] == least)
        return super().successful(candidates, leaders, differences, ids)

    def elect_leader(self):
        # Grow the least candidate ID from its high end. If the next zero
        # extension has no candidate, enter a one in the replicated prefix.
        for j in reversed(range(len(self.identifier))):
            high = tuple(zip(self.minimum[j+1:], self.identifier[j+1:]))
            condition = [("candidate",1), *self.equals(self.identifier[j:],0)]
            for minimum, local in high:
                yield ("cx", minimum, local)
            yield from self.flag(condition, "conflict")
            yield ("count", "conflict", "eq", 0, self.minimum[j])
            yield from self.flag(condition, "conflict")
            for minimum, local in reversed(high):
                yield ("cx", minimum, local)
        for minimum, local in zip(self.minimum, self.identifier):
            yield ("cx", minimum, local)
        yield from self.flag([("candidate",1), *self.equals(self.identifier,0)], "leader")
        for minimum, local in zip(self.minimum, self.identifier):
            yield ("cx", minimum, local)

    def record_duplicate(self, t):
        yield from self.flag(self.equals(self.stamp, t), "sender")
        yield from self.message()
        # Equal IDs become the zero word; sender and stationary ID are restored
        # before the original token hop. The first conflict time stays stored.
        for received, local in zip(self.message_id, self.identifier):
            yield ("cx", received, local)
        condition = [("present",1), ("sender",0), ("mark",1), *self.equals(self.identifier,0)]
        yield from self.flag(condition, "conflict")
        yield from self.time_flag((("conflict",1),), self.conflict_time, t)
        for j, site in enumerate(self.conflict_time):
            if t >> j & 1:
                yield ("cx", "take", site)
        yield from self.time_flag((("conflict",1),), self.conflict_time, t)
        yield from self.flag(condition, "conflict")
        for received, local in zip(self.message_id, self.identifier):
            yield ("cx", received, local)
        yield from reversed(tuple(self.message()))
        yield from self.flag(self.equals(self.stamp, t), "sender")

    def gates(self):
        if self.elect:
            yield from self.elect_leader()
        yield from self.scan()
        for t in range(1, self.hops+1):
            yield from self.record_duplicate(t)
            yield from self.hop(t)
        yield from self.flag([("found",1), *self.equals(self.conflict_time,0)], "local_good")
        yield ("count", "leader", "eq", 1, "unique_leader")
        yield ("count", "mark", "le", self.hops, "within_cap")
        yield ("count", "local_good", "eq", self.k, "all_good")
        yield ("broadcast", "difference", "odd_difference")
        yield from self.flag((("unique_leader",1), ("within_cap",1),
                              ("all_good",1), ("odd_difference",0)), "accept")
        yield ("cx", "seed_value", "report")
        yield ("cx", "seed_value", "output")
        yield ("ccx", "accept", "output", "report")
        yield ("cx", "seed_value", "output")

    def evaluate(self, gates, registers):
        # Group the ordinary gates so the original bit-sliced evaluator handles
        # complete stretches between the three native population comparisons.
        for is_count, chunk in groupby(gates, key=lambda gate: gate[0] == "count"):
            if not is_count:
                super().evaluate(chunk, registers)
                continue
            for _, source, relation, bound, dest in chunk:
                value = registers[source].bit_count()
                satisfied = value == bound if relation == "eq" else value <= bound
                if satisfied:
                    registers[dest] ^= (1 << self.k)-1
        return registers

    def draw(self, target, rng=None, exact=False):
        if target.k != self.k:
            raise ValueError("target and circuit must share the same ring")
        rng = SystemRandom() if rng is None else rng
        k, odds = self.k, target.wall_odds
        while True:
            ids = [rng.getrandbits(len(self.identifier)) for _ in range(k)]
            candidates = self.candidate_mask(rng)
            leaders = 0 if self.elect else sum((rng.randrange(k) == 0) << i for i in range(k))
            differences = sum((rng.randrange(odds.numerator+odds.denominator) >= odds.numerator) << i
                              for i in range(k))
            state = self.initial(candidates, leaders, rng.getrandbits(k), differences, ids)
            self.evaluate(self.gates(), state)
            if not exact or state["accept"]:
                heads = tuple((state["report"] >> i) & 1 for i in range(k))
                return target.complete(heads, rng)

    def resource_bounds(self):
        from collections import Counter
        from scored_marker_native_gates import ScoredTokenCompiler
        compiler = ScoredTokenCompiler(self.k, self.spacing, elect=self.elect)
        layers = rotations = 0
        for gate in compiler.gates():
            layers += gate[0] in ("row", "star_angles")
            rotations += gate == ("h", compiler.anchor)
        return layers, rotations, Counter(g[0] for g in self.gates())

    def printed_roles(self, decorated):
        from scored_marker_native_gates import ScoredTokenCompiler
        compiler = ScoredTokenCompiler(self.k, self.spacing, decorated, elect=self.elect)
        allocations = []
        for i in range(self.k):
            names = {name: compiler.orbit[v][i] for name,v in compiler.reg.items()}
            ports = {v: compiler.orbit[compiler.ports[compiler.reg[name]]][i]
                     for name,v in names.items()}
            start = i*compiler.stride
            shift = compiler.blocks[start]
            allocations.append((names, ports, (shift[0], shift[6+2*decorated]),
                                (compiler.blocks[start+1][-3], compiler.blocks[start+2][-3])))
        return compiler.anchor, allocations


class ScoredMarkerBroadcast:
    def __init__(self, target, spacing, *, elect=False):
        self.target = target
        self.program = CertifiedToken(target.k, spacing, elect=elect)
        self.geometry = success_probability(target.k, spacing, elect=elect)
        odds = target.wall_odds
        even_probability = (1+((1-odds)/(1+odds))**target.k)/2
        self.share = self.geometry * even_probability

    def head_probability(self, heads):
        target_prob = self.target.head_probability(heads)
        return self.share*target_prob + (1-self.share)/(1 << self.target.k)

    def probability(self, fullword):
        true_probability = self.target.probability(fullword)
        heads = tuple(fullword[i+1] for i in range(self.target.k))
        return true_probability*self.head_probability(heads)/self.target.head_probability(heads)

    def draw(self, rng=None):
        return self.program.draw(self.target, rng)
