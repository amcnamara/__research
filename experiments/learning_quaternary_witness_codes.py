"""Uniform witnesses in an unknown translated subgroup of (Z/4)^k.

The raw word consists of k low bits followed by k high bits. Subgroup
operations take polynomial time in k, even when the subgroup has 4^k words.
The tests include the Boolean encoding of an addition with carry and both
five-row native printers.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random

from learning_a_uniform_affine_hull import LearnedGroupCoset, draw_from_learned_set
from partial_native_pins_from_sampler_supports import outside


class QuaternaryGroup:
    def __init__(self, k):
        if type(k) is not int or k < 0:
            raise ValueError("the number of quaternary coordinates must be nonnegative")
        self.k = k
        self.mask = (1 << k)-1
        self.N = 1 << (2*k)

    def multiply(self, x, y):
        return x ^ y ^ ((x & y & self.mask) << self.k)

    def inverse(self, x):
        return x ^ ((x & self.mask) << self.k)

    def subtract(self, x, y):
        return self.multiply(x, self.inverse(y))

    def generated(self, words):
        return QuaternarySubgroup(self, words)

    def contains(self, subgroup, x):
        return subgroup.contains(x)

    def subgroup_size(self, subgroup):
        return subgroup.size

    def subgroup_draw(self, subgroup, rng):
        return subgroup.unrank(rng.randrange(subgroup.size))

    def ambient(self, rng):
        return rng.randrange(self.N)

    def pack(self, digits):
        digits = tuple(digits)
        if len(digits) != self.k or any(type(d) is not int or not 0 <= d < 4 for d in digits):
            raise ValueError("one digit from 0 to 3 is required per coordinate")
        return sum(((d & 1) << j) | ((d >> 1) << (j+self.k)) for j, d in enumerate(digits))

    def unpack(self, word):
        return tuple((word >> j & 1) + 2*(word >> (self.k+j) & 1) for j in range(self.k))


class QuaternarySubgroup:
    def __init__(self, group, generators=()):
        self.group = group
        self.lifts = {}
        self.even = {}
        for g in generators:
            self.insert(g)

    def _reduce_low(self, word):
        # Subtract lifted odd pivots in the quaternary group, preserving carry.
        while low := word & self.group.mask:
            pivot = low.bit_length()-1
            if pivot not in self.lifts:
                break
            word = self.group.subtract(word, self.lifts[pivot])
        return word

    def _insert_even(self, row):
        while row:
            pivot = row.bit_length()-1
            if pivot not in self.even:
                self.even[pivot] = row
                return
            row ^= self.even[pivot]

    def insert(self, word):
        if type(word) is not int or not 0 <= word < self.group.N:
            raise ValueError("invalid subgroup generator")
        word = self._reduce_low(word)
        low = word & self.group.mask
        if low:
            self.lifts[low.bit_length()-1] = word
            # Twice this lift is even with high mask equal to its low mask.
            self._insert_even(low)
        else:
            self._insert_even(word >> self.group.k)

    def contains(self, word):
        rest = self._reduce_low(word)
        return not (rest & self.group.mask) and not outside(rest >> self.group.k, self.even)

    def normal_form(self, word):
        """Canonical coset representative, including words outside the subgroup."""
        for pivot in sorted(self.lifts, reverse=True):
            if (word >> pivot) & 1:
                word = self.group.subtract(word, self.lifts[pivot])
        for pivot in sorted(self.even, reverse=True):
            if (word >> (self.group.k+pivot)) & 1:
                word ^= self.even[pivot] << self.group.k
        return word

    @property
    def size(self):
        return 1 << (len(self.lifts)+len(self.even))

    def unrank(self, bits):
        if not 0 <= bits < self.size:
            raise ValueError("coefficient word exceeds the subgroup")
        word = 0
        for lift in self.lifts.values():
            if bits & 1:
                word = self.group.multiply(word, lift)
            bits >>= 1
        for row in self.even.values():
            if bits & 1:
                word ^= row << self.group.k
            bits >>= 1
        return word


class QuaternaryGuide(LearnedGroupCoset):
    """Use the index-two maximal subgroup count for shorter Z4 training batches."""

    def __init__(self, k, D, guide):
        group = QuaternaryGroup(k)
        D = F(D)

        def checked(rng):
            word = guide(rng)
            if type(word) is not int or not 0 <= word < group.N:
                raise ValueError("the guide emitted a word outside the ambient group")
            return word

        super().__init__(group, D, checked)
        b = 2*k
        self.learning_draws = ceil(4*D*(3*b+4))
        self.license_draws = ceil(4*D*(b+4))


def sample_quaternary_witness_hull(k, D, guide, rng=None):
    return draw_from_learned_set(QuaternaryGuide(k, D, guide), rng)


def addition_clauses(offset=0, switch=0):
    """Proper clauses for z=x+y+offset on individually switched raw bits.

    Names 1,2,3 are the low bits of x,y,z and 4,5,6 their high bits. Names
    7 and 8 store the high input parity and the low carry. Both are uniquely
    determined once the six raw bits have been supplied.
    """
    if not 0 <= offset < 4 or not 0 <= switch < 64:
        raise ValueError("invalid quaternary offset or raw-bit switch")
    rules = (
        ((1,2,3), lambda a,b: a ^ b ^ (offset & 1)),
        ((4,5,7), lambda a,b: a ^ b),
        ((1,2,8), lambda a,b: int(a+b+(offset & 1) >= 2)),
        ((7,8,6), lambda a,b: a ^ b ^ (offset >> 1)),
    )
    rows = []
    for scope, gate in rules:
        for a, b in product((0,1), repeat=2):
            forbidden = (a, b, 1-gate(a,b))
            rows.append(tuple(-v if (bit ^ ((switch >> (v-1)) & 1)) else v
                              for v, bit in zip(scope, forbidden)))
    return tuple(rows)


def _direct_hull(group, generators):
    """Independent closure in ordinary integers mod four, used only at small sizes."""
    points = {tuple(0 for _ in range(group.k))}
    for word in generators:
        digits = group.unpack(word)
        points = {tuple((x+j*d) % 4 for x,d in zip(p,digits)) for p in points for j in range(4)}
    return {group.pack(p) for p in points}


def _check_groups():
    rng = Random(68241)
    group_laws = spans = tests = slots = 0
    for k in range(4):
        g = QuaternaryGroup(k)
        for x,y in product(range(g.N), repeat=2):
            p,q = g.unpack(x),g.unpack(y)
            assert g.unpack(g.multiply(x,y)) == tuple((a+b)%4 for a,b in zip(p,q))
            assert g.unpack(g.subtract(x,y)) == tuple((a-b)%4 for a,b in zip(p,q))
            group_laws += 2
        lists = list(product(range(g.N), repeat=2)) if k < 3 else []
        lists.extend(tuple(rng.choices(range(g.N), k=size)) for size in range(9) for _ in range(9))
        for words in lists:
            h = QuaternarySubgroup(g, words)
            reference = _direct_hull(g, words)
            assert {x for x in range(g.N) if h.contains(x)} == reference
            assert h.size == len(reference) and {h.unrank(i) for i in range(h.size)} == reference
            spans += 1
            tests += g.N
            slots += h.size
    return group_laws, spans, tests, slots


def _check_large_group():
    # All 192 high positions and the first 128 low positions are free. Random
    # high lifts mix the coordinates; the group still has exactly 2^320 atoms.
    rng = Random(1982156)
    group = QuaternaryGroup(192)
    rows = [(1 << j) | (rng.getrandbits(192) << 192) for j in range(128)]
    rows += [1 << (192+j) for j in range(128,192)]
    rng.shuffle(rows)
    shift = rng.randrange(group.N)
    flat = group.generated(iter(rows))
    assert flat.size == 1 << 320
    for _ in range(256):
        x = group.multiply(shift, group.subgroup_draw(flat, rng))
        test = x ^ (1 << rng.randrange(128,192))
        assert group.contains(flat, group.subtract(x, shift))
        assert not group.contains(flat, group.subtract(test, shift))
    return 512


def _native_lift(blocks, clauses, source, anchor, root, decorated):
    # Use one passed literal as the path-changing port. A completely false
    # clause uses no change and pays one closing row. Its lower bound is one:
    # with all source literals false, avoiding a port failure forces the path
    # constant, which always fails one of the four signed closing clauses.
    word = source | (root << (anchor-1))
    step = 7 if decorated else 5
    for row, block in zip(clauses, blocks):
        parent = root
        changed = False
        for j, literal in enumerate(row):
            port = block[j*step:(j+1)*step]
            target, right, helper = -port[0][1], port[2][-1], port[4][-1]
            truth = bool((source >> (abs(literal)-1) & 1) ^ (literal < 0))
            child = parent ^ (truth and not changed)
            changed |= truth
            word |= (child << (target-1)) | (1 << (right-1)) | (1 << (helper-1))
            if decorated:
                word |= (1-parent) << (port[5][-1]-1)
            parent = child
    return word


def _check_print():
    from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native

    g = QuaternaryGroup(3)
    plain = {g.pack((x,y,(x+y)%4)) for x,y in product(range(4), repeat=2)}
    # 0 is present. These two true triples XOR to (1,1,0), which needs z=2.
    assert 0 in plain and g.pack((1,0,1)) ^ g.pack((0,1,1)) not in plain
    sources = lifts = checked_rows = 0
    for offset, switch in product(range(4), range(64)):
        rows = addition_clauses(offset, switch)
        assert len(rows) == len(set(rows)) == 16
        masks = literal_masks(rows)
        fiber = Counter(x & 63 for x in range(256) if loss(masks, x) == 0)
        good = {g.pack((x,y,(x+y+offset)%4)) ^ switch for x,y in product(range(4), repeat=2)}
        assert fiber == {x:1 for x in good}
        a = min(good)
        h = QuaternarySubgroup(g, (g.subtract(x,a) for x in good))
        assert {g.multiply(a,h.unrank(j)) for j in range(h.size)} == good
        sources += 256
        if switch not in (0, 13, 42, 63):
            continue
        for decorated in (False,True):
            anchor, _, blocks = print_native(rows, decorated)
            native = literal_masks(r for block in blocks for r in block)
            for source, root in product(range(256), range(2)):
                word = _native_lift(blocks, rows, source, anchor, root, decorated)
                assert loss(native, word) == loss(masks, source)
                checked_rows += len(native)
                lifts += 1
    return sources, lifts, checked_rows


def _check_sampler():
    g = QuaternaryGroup(3)
    basis = (0, g.pack((1,0,1)), g.pack((0,1,1)))
    observations = set()
    rng = Random(312651)
    draws = tape_calls = 0
    for switch in (0, 3, 21, 63):
        for offset in range(4):
            shift = g.pack((0,0,offset))
            words = tuple(g.multiply(x,shift) ^ switch for x in basis)
            actual = {g.multiply(x,shift) ^ switch for x in _direct_hull(g, basis)}
            guide = lambda r: words[r.randrange(3)]
            for _ in range(48):
                x = sample_quaternary_witness_hull(3, 1, guide, rng)
                assert x in actual
                observations.add((switch, offset, x not in words))
                draws += 1
            assert LearnedGroupCoset(g, 1, guide).draw(rng) in actual
            draws += 1
    assert len(observations) == 32

    class Tape:
        def __init__(self, entries):
            self.entries = iter(entries)

        def randrange(self, stop):
            bound, value = next(self.entries)
            assert bound == stop and 0 <= value < bound
            return value

    # A legal exact tape first learns just zero. It detects an escaping
    # sample and opens the half trigger, then licenses a missing guide atom.
    # A first full legal training batch licenses the point; the immediate
    # geometric exit is a realizable path through the reciprocal factory.
    ops = QuaternaryGuide(3, 1, lambda r: basis[r.randrange(3)])
    absent = g.pack((1,1,2))
    learn_point = [(3,0)]*(ops.learning_draws+1)
    fresh_full = [(3,1),(3,2)]+[(3,0)]*(ops.license_draws-2)+[(2,0)]
    entries = learn_point + [(3,1),(2,0), (64,absent)] + fresh_full
    tape = Tape(entries)
    assert draw_from_learned_set(ops, tape) == absent and next(tape.entries, None) is None
    tape_calls += len(entries)

    # Here the proper-flat trigger takes an actual input-coin step in the
    # scaled factory: all detector trials miss, the walk moves down to zero,
    # and the next reciprocal coin exits. The first subsequent proposal is in
    # the learned singleton and gets rejected by a separately licensed y.
    trigger = [(3,1), (2,1), (3,0)] + [(3,0)]*ops.detector_draws + [(2,0)]
    reject_inside = [(64,0)] + fresh_full + [(1,0), (64,basis[1])] + fresh_full
    entries = learn_point + trigger + reject_inside + [(64,absent)] + fresh_full
    tape = Tape(entries)
    assert sample_quaternary_witness_hull(3, 1, ops.guide, tape) == absent
    assert next(tape.entries, None) is None
    return draws, tape_calls+len(entries)


if __name__ == "__main__":
    print("Group laws, subgroups, memberships, coefficient words", *_check_groups())
    print("Translated 192-coordinate memberships on a 2^320-word subgroup", _check_large_group())
    print("Source words, native lifts, native row evaluations", *_check_print())
    print("Public draws and fixed-tape random choices", *_check_sampler())
