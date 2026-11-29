"""Sample a matching with specified binary checks and equal free-row marginals.

Rows of the ternary source are vertices of the conflict graph. A row indicator is
one when the row belongs to the matching. With Q colors, conflict degree Delta,
and restricted check rank b, minimum nonzero check weight > (2Q+2Delta)b
suffices for the greedy construction. It need not compute that minimum.
"""

from collections import Counter
from fractions import Fraction
from random import Random, SystemRandom

from odd_bases_on_signed_source_clauses import odd_equation
from overlapping_matching_error_patches import PatchParity, indices
from replicated_source_syndromes import basis, preimage, xor_all


def syndrome(word, checks):
    return sum(((word & check).bit_count() % 2) << j for j, check in enumerate(checks))


def spread(mask, sites):
    return sum(1 << sites[j] for j in indices(mask))


class MatchingParityColoring:
    """Masks index supplied source rows from zero. Targets index checks in order."""

    def __init__(self, scopes, checks=(), target=0, pins=None, colors=None):
        scopes = tuple(scopes)
        checks = tuple(checks)
        n = len(scopes)
        graph = PatchParity(scopes, (0,)*n)
        if any(type(row) is not int or not 0 <= row < 1 << n for row in checks):
            raise ValueError("check outside the source row set")
        if type(target) is not int or not 0 <= target < 1 << len(checks):
            raise ValueError("target outside the supplied check list")
        pins = {} if pins is None else dict(pins)
        if any(type(i) is not int or not 0 <= i < n or v not in (0, 1) for i, v in pins.items()):
            raise ValueError("invalid pinned row")
        ones = sum(1 << i for i, v in pins.items() if v)
        blocked = sum(1 << i for i in pins)
        for i in indices(ones):
            if graph.near[i] & ones:
                raise ValueError("adjacent pinned ones")
            blocked |= graph.near[i]
        self.free = ((1 << n)-1) & ~blocked
        self.delta = max(((graph.near[i] & self.free).bit_count() for i in indices(self.free)),
                         default=0)
        self.Q = self.delta+1 if colors is None else colors
        if type(self.Q) is not int or self.Q <= self.delta:
            raise ValueError("need more colors than the free graph degree")

        columns = [syndrome(1 << i, checks) for i in range(n)]
        effective = target ^ syndrome(ones, checks)
        pivots = basis(columns[i] for i in indices(self.free))
        self.rank = len(pivots)
        if preimage(pivots, effective) is None:
            raise ValueError("the parity target conflicts with pins or dependent checks")

        remaining = self.free
        classes = [0]*self.Q
        first_bases = []
        for c in range(self.Q):
            eligible = remaining
            for phase in range(2):
                # Restart the rank test for the second basis, retaining the
                # conflict exclusions and the first basis's reserved rows.
                selected = []
                for _ in range(self.rank):
                    current = basis(columns[i] for i in selected)
                    choice = next((i for i in indices(eligible)
                                   if preimage(current, columns[i]) is None), None)
                    if choice is None:
                        raise ValueError("could not reserve two independent bases per color")
                    selected.append(choice)
                    bit = 1 << choice
                    classes[c] |= bit
                    remaining &= ~bit
                    eligible &= ~(bit | graph.near[choice])
                if phase == 0:
                    first_bases.append(selected)
        for i in indices(remaining):
            available = (c for c, mask in enumerate(classes) if not mask & graph.near[i])
            c = min(available, key=lambda j: classes[j].bit_count())
            classes[c] |= 1 << i

        self.classes = tuple(classes)
        self.charts = []
        for mask, reserved in zip(classes, first_bases):
            primary = basis(columns[i] for i in reserved)
            origin = ones | spread(preimage(primary, effective), reserved)
            other = mask & ~sum(1 << i for i in reserved)
            directions = tuple((1 << i) | spread(preimage(primary, columns[i]), reserved)
                               for i in indices(other))
            self.charts.append((origin, directions))

    def realize(self, color, coins):
        """Choose the affine solution with the indicated binary free coordinates."""
        if type(color) is not int or not 0 <= color < self.Q:
            raise ValueError("unknown color")
        origin, directions = self.charts[color]
        if type(coins) is not int or not 0 <= coins < 1 << len(directions):
            raise ValueError("free-coordinate word outside this color chart")
        return origin ^ xor_all(directions[j] for j in indices(coins))

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        color = rng.randrange(self.Q)
        return self.realize(color, rng.getrandbits(len(self.charts[color][1])))


def prism_chain(blocks, length):
    """Cubic prism rows; consecutive blocks identify one old variable apiece."""
    rows = []
    next_site = 1
    previous_bridge = None
    for block in range(blocks):
        upper = list(range(next_site, next_site+length))
        lower = list(range(next_site+length, next_site+2*length))
        rungs = list(range(next_site+2*length, next_site+3*length))
        next_site += 3*length
        if previous_bridge is not None:
            rungs[0] = previous_bridge
        previous_bridge = rungs[length//2]
        for lane, rails in enumerate((upper, lower)):
            for i, rung in enumerate(rungs):
                sign = (-1)**((i % 5) + lane + block)
                rows.append((sign*rails[i-1], rails[i], rung))
    return tuple(rows)


def minimum_weight(checks, free):
    # Finite audit only. Dependent combinations that vanish are excluded.
    forms = {0}
    for row in checks:
        forms |= {v ^ (row & free) for v in forms}
    return min((v.bit_count() for v in forms if v), default=None)


def is_matching(scopes, word):
    used = set()
    for i in indices(word):
        names = set(map(abs, scopes[i]))
        if used & names:
            return False
        used.update(names)
    return True


def audit(scopes, checks, target, pins, colors, rng, exhaustive):
    sampler = MatchingParityColoring(scopes, checks, target, pins, colors)
    ell = minimum_weight(checks, sampler.free)
    assert ell is None or ell > (2*sampler.Q + 2*sampler.delta)*sampler.rank
    ones = sum(1 << i for i, v in pins.items() if v)
    disjoint = 0
    chart_atoms = 0
    actual_means = Counter()
    for c, (mask, (origin, directions)) in enumerate(zip(sampler.classes, sampler.charts)):
        assert not disjoint & mask and is_matching(scopes, mask | ones)
        disjoint |= mask
        assert (origin & ~mask) == ones and syndrome(origin, checks) == target
        assert all(not d & ~mask and syndrome(d, checks) == 0 for d in directions)
        assert len(basis(directions)) == len(directions) == mask.bit_count()-sampler.rank
        covered = 0
        for direction in directions:
            covered |= direction
        assert covered == mask  # Each coordinate reads a nonconstant affine form.
        if exhaustive:
            atoms = [sampler.realize(c, key) for key in range(1 << len(directions))]
            coords = list(indices(mask))
            allowed = {ones | spread(k, coords) for k in range(1 << len(coords))
                       if syndrome(ones | spread(k, coords), checks) == target}
            assert len(atoms) == len(allowed) and set(atoms) == allowed
            for word in atoms:
                assert is_matching(scopes, word)
                for i in indices(word):
                    actual_means[i] += Fraction(1, sampler.Q*len(atoms))
            chart_atoms += len(atoms)
    assert disjoint == sampler.free
    if exhaustive:
        for i in range(len(scopes)):
            expected = Fraction(1, 2*sampler.Q) if sampler.free >> i & 1 else (ones >> i & 1)
            assert actual_means[i] == expected

    draws = [sampler.draw(rng) for _ in range(12)]
    for word in draws:
        assert is_matching(scopes, word) and syndrome(word, checks) == target
        assert all(word >> i & 1 == v for i, v in pins.items())
    return sampler.free.bit_count(), chart_atoms, draws


def main():
    rng = Random(71429)
    words = atoms = coordinates = systems = lifted = 0
    small = prism_chain(1, 11)
    small_all = (1 << len(small))-1
    # Opposite joint syndromes on these same rows have the same free marginals.
    for pins in ({}, {2: 0}, {0: 1, 5: 0}):
        for checks, target in (((), 0), ((small_all,), 0), ((small_all,), 1)):
            n, count, samples = audit(small, checks, target, pins, 4, rng, True)
            coordinates += n
            atoms += count
            words += len(samples)
            systems += 1

    size = 88
    large = prism_chain(3, size//2)
    graph = PatchParity(large, (0,)*len(large))
    group = [((1 << size)-1) << (size*i) for i in range(3)]
    source = [odd_equation(row) for row in large]
    rhs = sum(y << i for i, (_, y) in enumerate(source))
    for check in group:
        assert xor_all(source[i][0] for i in indices(check)) == 0
    assert len(graph.rows)-graph.rank == 3  # These three form all dependencies.
    reachable = 1
    while True:
        grown = reachable
        for i in indices(reachable):
            grown |= graph.near[i]
        if grown == reachable:
            break
        reachable = grown
    assert reachable.bit_count() == len(large)
    old_columns = [sum(((r >> i) & 1) << j for j, (r, _) in enumerate(source))
                   for i in range(max(r.bit_length() for r, _ in source))]
    lifts = basis(old_columns)
    a, b, c = group
    menus = [(a ^ b ^ c,), (a ^ b, b ^ c), (a, b, c), (a, b, c, a ^ c)]
    for pins in ({}, {0: 1, 8: 0, size+17: 1, 2*size+21: 0}):
        for checks in menus:
            targets = {syndrome(spread(k, (0, size, 2*size)), checks) for k in range(8)}
            for target in sorted(targets):
                n, count, samples = audit(large, checks, target, pins, 6, rng, False)
                coordinates += n
                atoms += count
                words += len(samples)
                systems += 1
                if len(checks) >= 3 and target == syndrome(rhs, checks):
                    for match in samples:
                        truth = preimage(lifts, rhs ^ match)
                        assert truth is not None
                        assert all(((truth & row).bit_count() % 2) ^ y == (match >> i & 1)
                                   for i, (row, y) in enumerate(source))
                        lifted += 1
    for checks, target, pins in (((a, a), 1, {}), ((), 0, {0: 1, 1: 1})):
        try:
            MatchingParityColoring(large, checks, target, pins, 6)
        except ValueError:
            continue
        raise AssertionError("accepted inconsistent matching pins or checks")
    print(f"{systems} pinned joint systems, {coordinates} free marginals, "
          f"{atoms} exhaustive conditional atoms, {words} actual matching draws, "
          f"{lifted} lifts through all {len(large)} signed rows")


if __name__ == "__main__":
    main()
