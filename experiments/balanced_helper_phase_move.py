"""Reversible phase flips on complete native words of the all-A three-lap cycle."""

from fractions import Fraction as F
from itertools import product
from random import Random, SystemRandom

from check_affine_xor_path_evidence import direct_loss
from passive_packet_perfect_sample import coin
from planar_cold_clause_partition import COLD
from signed_helper_lap_orbits import print_law
from walls_on_three_frustrated_triangle_laps import PATTERNS, class_laps


def _phase_law(order, corners, require_balance):
    order = tuple(order)
    length = len(order)
    n = length // 3
    if (not n or n % 2 or sorted(order) != list(range(3*n))
            or any(mark % 3 != i//n for i, mark in enumerate(order))):
        raise ValueError("use three even laps, each visiting every triangle once in its named role")
    corners = tuple(tuple(c) for c in corners)
    if len(corners) != length or any(len(c) != 2 or any(h not in (0, 1) for h in c) for c in corners):
        raise ValueError("supply one pair of binary helper-corner bits per printed position")
    for i, (a, _) in enumerate(corners):
        before = (i//n)*n + (i-1) % n
        if require_balance and corners[before][1] == a:
            raise ValueError("the two corner incidences at each closed-lap state must have opposite signs")
    return print_law(order, corners)


def balanced_helper_law(order, corners):
    """Print the balanced all-A packets with helper corners in tour order."""
    return _phase_law(order, corners, True)


def ranked_helper_sources(old_enabled, new_enabled):
    """Match ranks with enabled helpers first, then disabled helpers, both in tour order."""
    length = len(old_enabled)
    if len(new_enabled) != length:
        raise ValueError("the two enabled sets must be on the same printed positions")
    def ordering(enabled):
        return [i for flag in (True, False) for i, value in enumerate(enabled) if value == flag]
    sources = [None]*length
    for old, new in zip(ordering(old_enabled), ordering(new_enabled), strict=True):
        sources[new] = old
    return tuple(sources)


class RankedHelperPhaseMove:
    """Full-word Metropolis proposals using the closed-lap helper ranks at any signing."""
    _require_balance = False

    def __init__(self, order, corners, t=COLD):
        self.order = tuple(order)
        self.corners = tuple(tuple(c) for c in corners)
        self.law = _phase_law(self.order, self.corners, self._require_balance)
        self.t = F(t)
        if not 0 < self.t <= 1:
            raise ValueError("use a positive thermal weight at most one")
        self.n = len(self.order)//3
        self.length = len(self.order)
        packets = [f.packet for f in self.law.transfers]
        self.states = tuple(p.left for p in packets)
        self.helpers = tuple(p.helpers[0] for p in packets)
        self.edges = tuple(p.edge for p in packets)
        self.sites = tuple(sorted({abs(lit) for row in self.law.clauses for lit in row}))
        self.successor = tuple((i+1) % self.length for i in range(self.length))
        self.closed_successor = tuple((i//self.n)*self.n + (i+1) % self.n for i in range(self.length))
        # This literal reference differs only in the three packet destinations.
        closed = list(self.law.core_rows)
        for i, p in enumerate(packets):
            dest = self.states[self.closed_successor[i]]
            closed.extend(tuple((dest if lit > 0 else -dest) if abs(lit) == p.right else lit
                                for lit in row) for row in p.rows)
        self.closed_clauses = tuple(closed)

    def loss(self, word, closed=False):
        return direct_loss(self.closed_clauses if closed else self.law.clauses, word)

    def _put_geometry(self, word, edge_bits):
        by_mark = [0]*self.length
        for mark, bit in zip(self.order, edge_bits):
            by_mark[mark] = bit
        # Vertex 2j+3 is also the root of triangle j+1. Starting at vertex 1
        # reconstructs the whole chain, preserving its orientation and all pads.
        for j in range(self.n):
            left = 2*j+1
            a, b, c = by_mark[3*j:3*j+3]
            if a ^ b ^ c:
                raise ValueError("requested differences do not close on a named triangle")
            word[left+1] = word[left] ^ a
            word[left+2] = word[left+1] ^ b

    def enabled(self, states):
        return tuple((states[i], states[j]) == self.corners[i] for i,j in enumerate(self.closed_successor))

    def helper_sources(self, old, new):
        return ranked_helper_sources(self.enabled(old), self.enabled(new))

    def transform(self, word, mask):
        """The microscopic group action for a tuple of three even-parity lap bits."""
        mask = tuple(mask)
        if mask not in PATTERNS:
            raise ValueError("use an even three-bit lap mask")
        if any(word.get(v) not in (0, 1) for v in self.sites):
            raise ValueError("expected a complete word on all printed sites")
        change = tuple(mask[i//self.n] for i in range(self.length))
        source_states = tuple(word[v] for v in self.states)
        target_states = tuple(h ^ g for h, g in zip(source_states, change))
        image = dict(word)
        self._put_geometry(image, (word[u] ^ word[v] ^ g for (u,v), g in zip(self.edges, change)))
        image.update(zip(self.states, target_states))
        for dest, src in enumerate(self.helper_sources(source_states, target_states)):
            image[self.helpers[dest]] = word[self.helpers[src]]
        return image

    def _accept(self, old, new, closed=False):
        return self.t**max(0, self.loss(new,closed)-self.loss(old,closed))

    def acceptance(self, word, mask, *, closed=False):
        return self._accept(word, self.transform(word, mask), closed)

    def step(self, word, rng=None):
        """One symmetric uniform group proposal, accepted against actual printed loss."""
        rng = SystemRandom() if rng is None else rng
        image = self.transform(word, PATTERNS[rng.randrange(4)])
        return image if coin(self._accept(word, image), rng) else dict(word)

    def lower_side(self, word):
        return 2*sum(1 ^ word[v] ^ (i%2) for i,v in enumerate(self.states[:self.n])) < self.n

    def minimum_word(self):
        """Witness the 9n/2 lower bound whenever a global alternating geometry closes."""
        for phase in (0, 1):
            edges = tuple(phase ^ (i%2) for i in range(self.length))
            word = dict.fromkeys(self.sites, 0)
            try:
                self._put_geometry(word, edges)
            except ValueError:
                continue
            word.update((v, 1-b) for v,b in zip(self.states, edges))
            word.update(dict.fromkeys(self.helpers, 1))
            assert self.loss(word) == 9*self.n//2
            return word
        raise ValueError("this order has no legal globally alternating geometric record")


class BalancedHelperPhaseMove(RankedHelperPhaseMove):
    """The balanced signs certify uniform full-word acceptance of at least t^4."""
    _require_balance = True


def signed_corners(first, n):
    """Use the opposite of each closed successor's first sign at its incoming port."""
    return tuple((a, 1-first[(i//n)*n + (i+1)%n]) for i,a in enumerate(first))


def finite_checks():
    rng = Random(196671)
    ranks = literal = flows = actions = crossings = 0
    max_seam = max_move = 0
    for n in (4, 12):
        order = class_laps(n, rng)
        length = len(order)
        signs = [(0,)*length, tuple(i%2 for i in range(length)), tuple(rng.randrange(2) for _ in order)]
        for first in signs:
            model = BalancedHelperPhaseMove(order, signed_corners(first, n))
            assert len(model.law.clauses) == 51*n and len(model.sites) == 11*n+1
            assert all(len(row) == len(set(map(abs, row))) == 3 for row in model.law.clauses)
            witness = model.minimum_word()
            assert 16*model.loss(witness) >= len(model.law.clauses)
            if n == 4:
                # Symbolic helper labels simultaneously test the transport of all
                # possible bit patterns. Enumerate every private word at this size.
                for h in product(range(2), repeat=length):
                    for mask in PATTERNS:
                        k = tuple(x ^ mask[i//n] for i,x in enumerate(h))
                        p = model.helper_sources(h, k)
                        assert sorted(p) == list(range(length))
                        inverse = model.helper_sources(k, h)
                        assert tuple(p[j] for j in inverse) == tuple(range(length))
                        ranks += 1
            for index in range(40):
                x = witness if index == 0 else {v:rng.randrange(2) for v in model.sites}
                h = [x[v] for v in model.states]
                b = [x[u] ^ x[v] for u,v in model.edges]
                losses = []
                for closed, successor in ((True, model.closed_successor), (False, model.successor)):
                    endpoint = sum(bit*(h[i]-h[j]) for i,(j,bit) in enumerate(zip(successor,b)))
                    bad = sum(x[model.helpers[i]] == 0 and (h[i],h[j]) == model.corners[i]
                              for i,j in enumerate(successor))
                    d = model.loss(x, closed)
                    assert d == 2*length + endpoint + bad
                    losses.append(d)
                    literal += 1
                assert abs(losses[0]-losses[1]) <= 3
                max_seam = max(max_seam, abs(losses[0]-losses[1]))
                leave = F(0)
                for g in PATTERNS:
                    y = model.transform(x, g)
                    assert model.loss(y, True) == losses[0]
                    dy = model.loss(y)
                    assert abs(dy-losses[1]) <= 4
                    max_move = max(max_move, abs(dy-losses[1]))
                    alpha, back = model.acceptance(x,g), model.acceptance(y,g)
                    assert alpha >= model.t**4 and model.t**losses[1]*alpha == model.t**dy*back
                    flows += 1
                    if not model.lower_side(y):
                        leave += alpha/4
                    for f in PATTERNS:
                        assert model.transform(y, f) == model.transform(x, tuple(a^b for a,b in zip(g,f)))
                        actions += 1
                if model.lower_side(x):
                    assert leave >= model.t**4/2
                    crossings += 1
                z = model.step(x, rng)
                assert any(model.transform(x, g) == z for g in PATTERNS)
    return ranks, literal, flows, actions, crossings, max_seam, max_move


def seam_checks():
    endpoint_cases = helper_cases = 0
    triples = tuple(product((0, 1), repeat=3))
    for s, g in product(triples, PATTERNS):
        changed = tuple(x ^ y for x,y in zip(s, g))
        for b in triples:
            geom = tuple(x ^ y for x,y in zip(b, g))
            delta = sum(geom[i]*(changed[i]-changed[(i+1)%3]) - b[i]*(s[i]-s[(i+1)%3])
                        for i in range(3))
            assert abs(delta) <= 1
            if any(g):
                k = g.index(0)
                assert delta == int(b[(k-1)%3] == s[k]) - int(b[k] != s[(k+1)%3])
            endpoint_cases += 1
        if not any(g):
            continue
        for end, corners in product(triples, product(product((0,1), repeat=2), repeat=3)):
            # At a mismatched seam, the row can change only if its departing
            # state meets the fixed first corner. This ignores helper values
            # entirely and therefore holds for arbitrary helper permutations.
            old = sum(s[i] != s[(i+1)%3] and end[i] == corners[i][0] for i in range(3))
            new = sum(changed[i] != changed[(i+1)%3] and end[i]^g[i] == corners[i][0] for i in range(3))
            assert old+new <= 3
            helper_cases += 1
    order = class_laps(4, Random(63))
    model = BalancedHelperPhaseMove(order, ((0,1),)*8+((1,0),)*4)
    word = dict.fromkeys(model.sites, 0)
    word[model.states[0]] = 1
    word.update((v, int(i%4 != 3)) for i,v in enumerate(model.helpers))
    mask = (1,0,1)
    image = model.transform(word, mask)
    assert model.loss(image, True) == model.loss(word, True)
    assert model.loss(image) == model.loss(word)+4
    assert model.acceptance(word,mask) == model.t**4 and model.lower_side(word) and not model.lower_side(image)
    return endpoint_cases, helper_cases, (model.loss(word), model.loss(image))


def unbalanced_checks():
    """Integrate every helper completion and compare the exact closed acceptance with the collapsed ratio."""
    rng = Random(71923)
    order = (0,3,1,4,2,5)
    averaged = cases = 0
    imbalances = set()
    for corners in (((0,0),)*6, ((0,1),(1,1),(1,1),(0,0),(1,0),(1,1))):
        model = RankedHelperPhaseMove(order, corners, F(2,7))
        for h in (0, 1, 3, 15, 21, 32, 49, 63):
            word = {v:rng.randrange(2) for v in model.sites}
            states = tuple((h >> i) & 1 for i in range(6))
            word.update(zip(model.states, states))
            enabled = model.enabled(states)
            for g in PATTERNS:
                new_states = tuple(x ^ g[i//2] for i,x in enumerate(states))
                diff = sum(model.enabled(new_states))-sum(enabled)
                imbalances.add(diff)
                mass = accepted = F(0)
                for helpers in product(range(2),repeat=6):
                    word.update(zip(model.helpers, helpers))
                    image = model.transform(word, g)
                    closed = model.loss(image, True) - model.loss(word, True)
                    actual = model.loss(image) - model.loss(word)
                    assert abs(actual-closed) <= 4
                    w = model.t**sum(e and not y for e,y in zip(enabled,helpers))
                    mass += w
                    accepted += w*model.t**max(0, closed)
                    cases += 1
                assert accepted/mass == ((1+model.t)/2)**max(0, diff)
                averaged += 1
    assert min(imbalances) <= -2 and max(imbalances) >= 2
    return cases, averaged, sorted(imbalances)


if __name__ == "__main__":
    print("Helper rank bijections, literal scores, detailed-balance pairs, group products, "
          "lower-side bounds and largest observed seam/move loss differences", finite_checks())
    print("Endpoint seam identities, helper change bounds and sharp literal energy pair", seam_checks())
    print("Unbalanced full configurations, exact conditional acceptances and observed count differences",
          unbalanced_checks())
