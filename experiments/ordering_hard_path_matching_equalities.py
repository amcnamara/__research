"""Prefix repairs and exact last-seam reference masses for the original six-copy path."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2
from random import Random

from check_affine_xor_path_evidence import direct_loss, encode, evidence_rows, satisfies
from check_two_layers_of_path_observations import equal, layers_for_rows, lift
from soft_matching_expander_first_edge import guard
from soft_matching_first_path_parity import sources
from visible_sharing import kernel_basis


MASK = (1 << 42)-1


def sites(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def set_bit(word, pos, value):
    return word ^ ((((word >> pos) & 1) ^ value) << pos)


class PrintedPrefix:
    def __init__(self, clauses):
        self.clauses = clauses
        self.triples, self.checks, self.pairs = layers_for_rows(7*len(clauses), evidence_rows(clauses))
        self.rows = [[] for _ in clauses]
        self.outgoing = [[] for _ in clauses]
        self.previous = []
        latest = {}
        for j, clause in enumerate(clauses):
            self.previous.append({abs(lit): latest[abs(lit)] for lit in clause if abs(lit) in latest})
            for slot, lit in enumerate(clause):
                pos = 42*j + 6*((1 << slot)-1)
                latest[abs(lit)] = (pos, int(lit > 0))
            for label in range(7):
                self.rows[j].extend(mask << (6*label) for mask in (5, 17))
        for check, rhs in self.checks:
            positions = tuple(sites(check))
            first, last = positions[0], positions[-1]
            if first//42 == last//42:
                self.rows[first//42].append(check >> (42*(first//42)))
            else:
                assert len(positions) == 2
                self.outgoing[first//42].append((first, last, rhs))
                self.rows[last//42].append(1 << (last % 42))
        assert all(len(links) <= 3 for links in self.outgoing)

    def write_cell(self, word, j, local):
        offset = 42*j
        word = (word & ~(MASK << offset)) | (local << offset)
        for left, right, rhs in self.outgoing[j]:
            word = set_bit(word, right, ((word >> left) & 1) ^ rhs)
        return word

    def repair(self, word, j):
        clause = self.clauses[j]
        assignment = dict.fromkeys(map(abs, clause), 0)
        for var, (pos, sign) in self.previous[j].items():
            assignment[var] = ((word >> pos) & 1) ^ sign
        return self.write_cell(word, j, lift(encode([clause], assignment)))

    def random_hard(self, rng):
        word = rng.getrandbits(42*len(self.clauses))
        for triple in self.triples:
            if rng.randrange(2):
                word |= triple
            else:
                word &= ~triple
        for mask, rhs in self.checks:
            if (word & mask).bit_count() % 2 != rhs:
                word ^= mask & -mask
        return word

    def admissible(self, word, matched):
        return (satisfies(self.checks, word) and equal(word, self.triples)
                and equal(word, self.pairs[:matched]))


def prefix_tests(rng):
    counts = Counter()
    examples = [guard(sources(4, no))[0] for no in (False, True)]
    examples.append([(1, -1, 1), (4, 2, 3), (-3, 1, -4), (4, -4, 4), (2, 1, 5)])
    for clauses in examples:
        path = PrintedPrefix(clauses)
        word = path.random_hard(rng)
        assert path.admissible(word, 0)
        for j in range(len(clauses)):
            whole = path.repair(word, j)
            assert path.admissible(whole, 21*(j+1))
            assert (whole ^ word).bit_count() <= 42+len(path.outgoing[j])
            rows = path.rows[j].copy()
            for step in range(21):
                directions = kernel_basis(rows, 42)
                assert len(directions) <= 24
                local = (whole >> (42*j)) & MASK
                for delta in directions:
                    if rng.randrange(2):
                        local ^= delta
                trial = path.write_cell(whole, j, local)
                assert path.admissible(trial, 21*j+step)
                next_pair = path.pairs[21*j+step]
                counts['failed next pair'] += not equal(trial, [next_pair])
                assert path.repair(trial, j) == whole
                counts['max distance'] = max(counts['max distance'], (whole ^ trial).bit_count())
                counts['prefix repairs'] += 1
                rows.append(3 << (2*step))
            word = whole
    return counts


def seam_words(rng):
    tested = 0
    for groups, no in product((4, 8), (False, True)):
        old = sources(groups, no)
        clauses, switch = guard(old)
        r = groups//4
        path = PrintedPrefix(clauses)
        link, = [edge for links in path.outgoing[:r] for edge in links if edge[1] >= 42*r]
        seam = link[0]//2
        for yc, yg, _ in product(range(2), range(2), range(5)):
            names = {abs(lit) for row in clauses for lit in row}
            assignment = {var: rng.randrange(2) for var in names}
            assignment[switch] = yg
            suffix = lift(encode(clauses[r:], assignment))
            prefix = lift(encode(clauses[:r], {switch: yc}))
            word = prefix | (suffix << (42*r))
            if yc != yg:
                word ^= 1 << link[0]
            assert equal(word, path.triples) and satisfies(path.checks, word)
            failed = [i for i, pair in enumerate(path.pairs) if not equal(word, [pair])]
            assert failed == ([seam] if yc != yg else [])
            loss = r*(1-yc)+direct_loss(clauses[r:], assignment)
            assert word.bit_count() == 18*len(clauses)+24*loss+yc-yg
            tested += 1
    return tested


def helper_weight(literal_truths, switch, denominator):
    a, b, c = literal_truths
    total = 0
    for helper in (0, 1):
        loss = int(not (not switch or a or helper)) + int(not (not helper or b or c))
        assert loss in (0, 1)
        total += denominator if loss == 0 else 1
    return total


def guard_masses(groups, no, bits):
    """Each integer is Z_switch times the common denominator of all helper factors."""
    denominator = 1 << (24*bits)
    rows = sources(groups, no)[:8]
    masses = []
    for switch in (0, 1):
        matrix = [[0, 0], [0, 0]]
        for a, b, c in product(range(2), repeat=3):
            entry = 1
            for row in rows:
                truths = tuple(x ^ (lit < 0) for x, lit in zip((a, b, c), row))
                entry *= helper_weight(truths, switch, denominator)
            matrix[a][b] += entry
        left, right = 1, 1
        for _ in range(groups):
            left, right = (left*matrix[0][0]+right*matrix[1][0],
                           left*matrix[0][1]+right*matrix[1][1])
        masses.append(left+right)
    return masses


def seam_masses(groups, no, bits):
    z0, z1 = guard_masses(groups, no, bits)
    power = 24*(groups//4)
    matched = (z1 << (bits*power)) + z0
    broken = (z0 << (bits*(power-1))) + (z1 << bits)
    return matched, broken


def transfer_tests():
    checks = 0
    # Independent sum over every old word and literal helper, before transfer.
    for groups, no, bits in product((1, 2, 4), (False, True), (1, 3)):
        rows = sources(groups, no)
        denominator = 1 << (24*bits)
        direct = [0, 0]
        for values in product(range(2), repeat=2*groups+1):
            for switch in (0, 1):
                weight = 1
                for row in rows:
                    a, b, c = (values[abs(lit)-1] ^ (lit < 0) for lit in row)
                    low = int(not (not switch or a))
                    high = int(not (b or c))
                    weight *= (1 if low else denominator)+(1 if high else denominator)
                direct[switch] += weight
                checks += 1
        assert direct == guard_masses(groups, no, bits)
        u = Fraction(1, denominator)
        ratio = Fraction(direct[1], direct[0])
        assert Fraction(direct[0], denominator**(8*groups)) == 2**(2*groups+1)*(64*(1+u)**2)**groups
        if no:
            assert ratio == (u*(1+u)**2/4)**groups
        else:
            lower = (1+u)**(3*groups) / 2**(5*groups+1)
            assert lower <= ratio <= lower*(1+32*u)**groups
    for oldbit, no in product((0, 1), (False, True)):
        assert sum(oldbit != (row[0] > 0) for row in sources(1, no)) >= 3
    # Rational checks of the physical envelope and the fixed entropy slack.
    assert 144*(Fraction(1, 2**96)+Fraction(1, 100*1024))*450 < Fraction(2, 3)
    assert Fraction(42*65, 32*450) < Fraction(1, 5)
    assert Fraction(35, 1024) < Fraction(2, 3*8)
    assert Fraction(39, 64)-Fraction(1, 5) > Fraction(2, 5)
    assert Fraction(90, 32) + Fraction(1, 5)-Fraction(89*24, 32) < -63
    assert Fraction(42*65, 450) < Fraction(13, 2)
    print(f"{checks} switch/old-word sums checked against the two-state transfer.")
    for groups, bits in ((4, 89), (16, 4), (32, 89)):
        odds = []
        for no in (False, True):
            match, fail = seam_masses(groups, no, bits)
            odds.append(round(log2(match)-log2(fail), 5))
            if groups == 4:
                if no:
                    assert match << 1800 < fail
                else:
                    assert match > fail << 40
            else:
                assert match < fail
        print(f"m={8*groups}, q=2^-{bits}, log2 last-seam odds on YES/NO: {odds}")


if __name__ == "__main__":
    rng = Random(33815)
    print(dict(prefix_tests(rng)))
    print(f"{seam_words(rng)} literal last-seam words on both promises.")
    transfer_tests()
