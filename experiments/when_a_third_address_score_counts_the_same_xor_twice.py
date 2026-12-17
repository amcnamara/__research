"""Two independent tapes have a reserve. Three can count a known XOR relation.

The first calculation uses the real signed 8-image pair. It checks a fixed
public pair of XOR clauses, without a solution or a permutation as input.
Its first channel combines three of the five original shares. The test of
larger ternary trees below is separate and uses only character supports.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    circuit,
    packed,
    parity,
    quotient,
    read,
    relabel,
    rename,
    satisfied,
)

# Two adjacent signed XOR scopes on this particular print. Arbitrary
# occurrences suffice for the real floor, after checking the clauses.
A, B, C, MID, OUT = -732873, -191146, 984598, -463359, 422125


def bit(x, j):
    return ((x >> (abs(j)-1)) & 1) ^ (j < 0)


def public(n, clauses):
    needed = {frozenset((i*x, j*y, -i*j*z))
              for x, y, z in [(A, B, MID), (MID, C, OUT)]
              for i, j in product((1, -1), repeat=2)}
    support = {abs(i) for i in [A, B, MID, C, OUT]}
    assert len(needed) == 8
    for row in clauses:
        if abs(row[0]) in support:
            needed.discard(frozenset(row))
    assert not needed
    model = read(n, clauses, power=4)
    cells, images = quotient(model, 256)
    assert all(x.bit_count() == 1 for x in cells)
    assert tuple(x.bit_length() for x in cells) == model.loops
    assert len(cells) == len(images) == 8
    return model.loops, images


def tests(left, right, last, proposed, u, v):
    # Table bits on the original physical word, with signed polarities.
    return 1, 1 ^ u ^ left, 1 ^ v ^ right, 1 ^ u ^ v ^ last ^ proposed


def real_count(words, loops, images, u, v):
    # Evaluate the actual chooser, including missed target and missed loop.
    raw = [packed(w, loops) for w in words]
    values = [tests(*(bit(w,j) for j in (A,B,C,OUT)), u, v) for w in words]
    masks = 1 << len(loops)
    base = [[parity(m & x) for x in raw] for m in range(masks)]
    wins = 0
    for target in images:
        for m, (a,b) in enumerate(base):
            shift = parity(m & target)
            for i in range(len(loops)):
                r, s = (x >> i & 1 for x in raw)
                for pattern, other in zip(*values):
                    wins += a ^ b ^ (r & (pattern ^ shift)) ^ (s & (other ^ shift))
    return F(wins, 4*masks*len(images)*len(loops))


def signed():
    printer, actual = circuit(400)
    n, rows = printer.full()
    cols, clauses = rename(n, rows, Random(847))
    del rows
    print("signed", n, len(clauses), flush=True)
    loops, images = public(n, clauses)
    words = [relabel(w, cols) for w in printer.pair(actual)]
    assert satisfied(clauses, *words)
    # Here A is the running prefix after share three. B,C are shares 4,5.
    assert [cols[j] for j in [72,64,69,73,74]] == [A,B,C,MID,OUT]
    left, right, last, out = [bit(words[0], j) for j in (A,B,C,OUT)]
    assert left ^ right ^ last == out
    assert all(not bit(words[0] ^ words[1], abs(j)) for j in (A,B,C,OUT))
    change = packed(words[0] ^ words[1], loops)
    assert change in images
    assert all(c.bit_count() == 4 for c in images)

    # Normalized excess using r/d = 1/2, N=8. Mode is fixed BEFORE
    # the independent tapes. Report the uniform average over four rules.
    moments = [0]*3
    fake = [0]*3
    effects = []
    for u, v in product(range(2), repeat=2):
        win = real_count(words, loops, images, u, v)
        q = 32*(win-F(1,2))
        assert q == F(sum(tests(left,right,last,out,u,v))-2,2)
        assert q in [0,1]
        # At each proposed root all hits are distinct and both suffix
        # bits are free. The proposed first bit is OUT with this polarity.
        sub = [F(sum(tests(left,right,last,s,u,v))-2,2) for s in [0,1]]
        effect = sum(t*(1-t) for t in sub)/2
        effects.append(effect)
        print("mode", u, v, "change", change, "real", win, "q", q,
              "formal", *sub, "quadratic", effect, flush=True)
        for j in range(3):
            moments[j] += q**(j+1)/4
            fake[j] += sum(t**(j+1) for t in sub)/8
    assert sorted(effects) == [F(-3,8)]+[F(1,8)]*3
    assert moments == [F(1,4)]*3
    assert fake == [F(1,4), F(1,4), F(5,32)]
    print("first through third", moments, fake)


def profiles(d, h):
    # Complete leaves, internal XOR outputs, the first-two child sums
    # and a proper incomplete prefix on any leaf. Distinct incomplete
    # prefixes of the same leaf can only reduce the available budget.
    n = 3**d
    full = (1 << n)-1
    taps = [(0,1<<j) for j in range(n)]
    for e in range(d+1):
        size = 3**e
        for j in range(0,n,size):
            taps.append((((1<<size)-1) << j, 0))
            if e:
                taps.append((((1<<(2*size//3))-1) << j, 0))
    out = {0}
    for p in range(1, h+1):
        for choice in combinations(taps,p):
            mask = partial = 0
            for a,b in choice:
                mask ^= a
                partial |= b
            if 2*mask.bit_count() > n:
                mask ^= full
            out.add(mask | partial)
    max_size = max(x.bit_count() for x in out)
    print("depth, taps, masks, max marked", d,h,len(out),max_size)
    assert 2*max_size < n
    if d <= 2:
        assert all((x | y) != full for x in out for y in out)
    third = (1 << (n//3))-1
    assert all((third << (j*n//3)) in out for j in range(3))
    assert sum(third << (j*n//3) for j in range(3)) == full


def independent():
    # Mixing the two opposite hidden requirements ON EACH TAPE leaves
    # q = p - 1/2 identically zero. Sharing that coin changes the statistic.
    a = [F(-1,16), F(1,16)]
    assert sum(x*(1-y) for x in a for y in a)/4 == 0
    assert sum(x*(1-x) for x in a)/2 == F(-1,256)


if __name__ == "__main__":
    independent()
    for depth, taps in ((1,1), (2,2), (3,3)):
        profiles(depth,taps)
    signed()
