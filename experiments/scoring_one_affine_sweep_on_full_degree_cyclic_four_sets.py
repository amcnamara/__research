"""Exact weak-bond selection and native 15+15 loss on distinct cyclic four-set orbits."""

from array import array
from dataclasses import dataclass
from functools import lru_cache
from math import log

from affine_heat_bath_on_received_signed_marks import PENALTY, power_bounds
from check_sat_loss_at_five_row_junctions import print_native
from css_regular_recognition import linear_solve
from equality_sign_queries import rank
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def open_positions(length, penalty, rng):
    """Generate the exact ordered Bernoulli positions by inverse geometric gaps."""
    if length < 0 or not 0 < penalty < 1:
        raise ValueError("expected a nonnegative length and a proper closing probability")
    start = 0
    approx = float(penalty)
    slope = log(approx) if 0 < approx < 1 else None
    while start < length:
        bits = 48
        prefix = rng.getrandbits(bits)

        def at_least(k):
            nonlocal prefix, bits
            if k == 0:
                return True
            guard = k.bit_length()+5
            while True:
                lo, hi = power_bounds(penalty, k, bits+guard)
                if (prefix+1) << guard <= lo:
                    return True
                if prefix << guard >= hi:
                    return False
                prefix = (prefix << 32) | rng.getrandbits(32)
                bits += 32

        remaining = length-start
        guess = remaining // 2 if slope is None else min(
            remaining, int(log((prefix+0.5)/(1 << bits))/slope))
        if at_least(guess):
            left = guess
            if left == remaining or not at_least(left+1):
                right = left+1
            else:
                left, right = left+1, remaining+1
        else:
            left, right = 0, guess
        while right-left > 1:
            middle = (left+right)//2
            if at_least(middle):
                left = middle
            else:
                right = middle
        if left == remaining:
            return
        yield start+left
        start += left+1


@dataclass(frozen=True)
class NativeScore:
    marked: int
    ordinary: int


class CyclicFourSetPrint:
    def __init__(self, width, orbit_count, noisy=True):
        """One pivot per translate, using only full, distinct four-set orbits at odd width."""
        if width < 7 or width % 2 == 0 or width.bit_length()*3 > 32:
            raise ValueError("expected odd width >=7 with offsets fitting in 32 bits")
        if orbit_count < 2 or orbit_count % 2:
            raise ValueError("an even positive orbit count balances the exterior signs")
        self.width = width
        self.bits = width.bit_length()
        self.field = (1 << self.bits)-1
        self.full = (1 << width)-1
        self.orbits = array("I")
        # List the unique lexicographically minimal rotation of the four cyclic gap lengths.
        for a in range(1, width//4+1):
            for b in range(2*a, width-2*a+1):
                for c in range(b+a, width-a+1):
                    gaps = (a, b-a, c-b, width-c)
                    if all(gaps <= gaps[j:]+gaps[:j] for j in (1, 2, 3)):
                        self.orbits.append((a << (2*self.bits)) | (b << self.bits) | c)
                        if len(self.orbits) == orbit_count:
                            break
                if len(self.orbits) == orbit_count:
                    break
            if len(self.orbits) == orbit_count:
                break
        if len(self.orbits) != orbit_count:
            raise ValueError("there are too few distinct four-site orbits")
        # Reverse the negative literal at active site zero in two opposite signed occurrences.
        self.flips = ({o: 1 << (-self.offsets(o)[1] % width) for o in (0, 1)} if noisy else {})
        self.pivots = width*orbit_count
        self.degree = 4*orbit_count

    def offsets(self, orbit):
        code = self.orbits[orbit]
        return code >> (2*self.bits), (code >> self.bits) & self.field, code & self.field

    def mask(self, orbit, position):
        return sum(1 << ((position+j) % self.width) for j in (0, *self.offsets(orbit)))

    def rotate(self, word, position):
        return ((word >> position) | (word << (self.width-position))) & self.full

    def draw(self, rng, penalty=PENALTY):
        before = rng.getrandbits(self.width)
        frozen = []
        opportunities = 0
        for address in open_positions(self.pivots, penalty, rng):
            opportunities += 1
            orbit, position = divmod(address, self.width)
            mask = self.mask(orbit, position)
            target = (self.flips.get(orbit, 0) >> position) & 1
            if (mask & before).bit_count() % 2 == target:
                frozen.append(mask)
        fresh = rng.getrandbits(self.width)
        correction = linear_solve((a, (a & (before^fresh)).bit_count() % 2) for a in frozen)
        return before, fresh^correction, [rng.getrandbits(self.width) for _ in range(14)], (
            opportunities, len(frozen), rank(frozen))

    def four_passive_slots(self, pool, family):
        start = (17*pool+7*family) % self.width
        return tuple((start+j) % self.width for j in range(4))

    def passive_counts(self, passive, family):
        positive = [0]*self.width
        negative = [0]*self.width
        for pool, word in enumerate(passive):
            slots = self.four_passive_slots(pool, family)
            s = (pool + family//2) % 2
            t = (pool + family) % 2
            for target, signs, offsets in ((positive, (s, 1-s), slots[:2]),
                                           (negative, (t, t), slots[2:])):
                false = self.full
                for offset, sign in zip(offsets, signs):
                    values = self.rotate(word, offset)
                    false &= values if sign else ~values
                for i in range(self.width):
                    target[i] += (false >> i) & 1
        return positive, negative

    def score(self, active, passive):
        if len(passive) != 14:
            raise ValueError("supply the fourteen independently sampled passive pools")
        parts = []
        for family in range(16):
            p, q = self.passive_counts(passive, family)
            baseline = sum(map(min, p, q))
            less = sum((a < b) << j for j, (a, b) in enumerate(zip(p, q)))
            greater = sum((a > b) << j for j, (a, b) in enumerate(zip(p, q)))
            parts.append((baseline, less, greater, self.full^less^greater))
        rotations = [self.rotate(active, i) for i in range(self.width)]
        wrong = cost = 0
        for orbit, code in enumerate(self.orbits):
            a = code >> (2*self.bits)
            b = (code >> self.bits) & self.field
            c = code & self.field
            va, vb, vc = rotations[a], rotations[b], rotations[c]
            flipped = self.flips.get(orbit, 0)
            wrong += (active^va^vb^vc^flipped).bit_count()
            f = (active & ~va) if orbit//2 % 2 else (~active & va)
            g = ((vb^flipped) & vc) if orbit % 2 else (~(vb^flipped) & ~vc)
            base, less, greater, tie = parts[orbit % 16]
            cost += base+(less & f).bit_count()+(greater & g).bit_count()+(tie & f & g).bit_count()
        return NativeScore(wrong, cost)

    def star(self, orbit, position):
        """Named ordinary clauses in the literal cyclic tag order."""
        a, b, c = self.offsets(orbit)
        site = lambda pool, offset: 1+pool*self.width+(position+offset) % self.width
        signed = lambda name, negative: -name if negative else name
        pivot = 15*self.width+orbit*self.width+position+1
        s, t = orbit//2 % 2, orbit % 2
        flip = (self.flips.get(orbit, 0) >> position) & 1
        pos = [(pivot, signed(site(0, 0), s), signed(site(0, a), 1-s))]
        neg = [(-pivot, signed(site(0, b), t^flip), signed(site(0, c), t))]
        family = orbit % 16
        for pool in range(14):
            a0, a1, a2, a3 = self.four_passive_slots(pool, family)
            s, t = (pool+family//2) % 2, (pool+family) % 2
            pos.append((pivot, signed(site(pool+1, a0), s), signed(site(pool+1, a1), 1-s)))
            neg.append((-pivot, signed(site(pool+1, a2), t), signed(site(pool+1, a3), t)))
        for bank, slot in zip((pos, neg), divmod((orbit*self.width+position) % 225, 15)):
            bank[0], bank[slot] = bank[slot], bank[0]
        return pos+neg


class IndexedNativeDraw:
    """Read every numbered clause and every assigned bit of the actual large printer."""
    def __init__(self, model, active, passive, decorated):
        self.model = model
        self.words = (active, *passive)
        self.anchor = 15*model.width + model.pivots + 1
        self.decorated = decorated
        self.private = 13 if decorated else 10
        _, _, (self.template,) = print_native([(1, 2, 3)], decorated)
        self.clause_count = len(self.template)*30*model.pivots
        self.name_count = self.anchor+30*self.private*model.pivots
        self.local_words = [lift_word([(1, 2, 3)], truth, decorated, 0, False) for truth in range(8)]

    def outside(self, name):
        pool, j = divmod(name-1, self.model.width)
        return (self.words[pool] >> j) & 1

    @lru_cache(maxsize=32)
    def owned_star(self, index):
        rows = self.model.star(*divmod(index, self.model.width))
        positive = negative = 0
        for p, a, b in rows:
            if self.outside(abs(a)) == (a < 0) and self.outside(abs(b)) == (b < 0):
                if p < 0:
                    negative += 1
                else:
                    positive += 1
        return rows, int(positive > negative)

    def value(self, name):
        if not 1 <= name <= self.name_count:
            raise ValueError("physical name outside the print")
        if name <= 15*self.model.width:
            return self.outside(name)
        if name < self.anchor:
            return self.owned_star(name-15*self.model.width-1)[1]
        if name == self.anchor:
            return 0
        old_index, offset = divmod(name-self.anchor-1, self.private)
        pivot, i = divmod(old_index, 30)
        rows, bit = self.owned_star(pivot)
        p, a, b = rows[i]
        truth = ((bit ^ (p < 0)) | ((self.outside(abs(a)) ^ (a < 0)) << 1)
                 | ((self.outside(abs(b)) ^ (b < 0)) << 2))
        return (self.local_words[truth] >> (4+offset)) & 1

    def clause(self, index):
        if not 0 <= index < self.clause_count:
            raise ValueError("physical clause outside the print")
        old_index, j = divmod(index, len(self.template))
        pivot, i = divmod(old_index, 30)
        rows, _ = self.owned_star(pivot)
        old = rows[i]
        result = []
        for a in self.template[j]:
            name = abs(a)
            if name <= 3:
                image = old[name-1]
            elif name == 4:
                image = self.anchor
            else:
                image = self.anchor + old_index*self.private + name-4
            result.append(-image if a < 0 else image)
        return tuple(result)
