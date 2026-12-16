"""Finite checks for priority among signed omissions of one common table.

A valid proposal excludes a specified partial output pattern. A solver
used to fill the public slots in the parity example is a parameter, not
a general universal decision procedure. Test actual wires separately.
"""

from itertools import product
from random import Random


def priority(n):
    # The first pattern has odd parity. None denotes an unspecified slot.
    odd = (1,)+(0,)*(n-1)
    return [odd] + [p for p in product((None,0,1), repeat=n) if p != odd]


def fits(pattern, responses):
    return all(a is None or a == b for a,b in zip(pattern,responses,strict=True))


def complete(pattern):
    row = [a or 0 for a in pattern]
    if None in pattern:
        row[pattern.index(None)] = sum(row) % 2
    assert fits(pattern,row)
    return tuple(row)


def restored(row):
    return tuple(row[:-1])+(sum(row[:-1]) % 2,)


def select(bank, bad, previous):
    # bad is the opposing prediction on the defect word for each proposal.
    # previous is its prediction on the existential earlier-success question.
    n = len(bank[0])
    active = [complete(p) for p,b,h in zip(bank,bad,previous,strict=True)
              if not b and not h]
    return tuple(int(any(row[j] for row in active)) for j in range(n))


def consult(bank, valid, bad=None, previous=None):
    if bad is None:
        bad = tuple(not x for x in valid)
    # Crucially, the middle WORD'S genuine answer uses the actual opposing
    # verdicts on smaller words, even if those verdicts are wrong.
    first = next((i for i,b in enumerate(bad) if not b), len(bank))
    truth = tuple(j > first for j in range(len(bank)))
    if previous is None:
        previous = truth
    return select(bank,bad,previous), any(x == y for x,y in zip(valid,bad)), truth != previous


def small_assignment_test():
    # All proposed constraints on two bits, with an arbitrary subset certified.
    n = 2
    bank = priority(n)
    cases, exceptions = 0, 0
    for bits in product((0,1), repeat=n):
        usable = [p for p in bank if not fits(p,bits)]
        for approved in product((0,1), repeat=len(usable)):
            ok = dict(zip(usable,approved))
            valid = tuple(ok.get(p,0) for p in bank)
            result = consult(bank,valid)
            assert result[1:] == (False,False)
            first = next((p for p in bank if ok.get(p)), None)
            assert result[0] == (complete(first) if first else (0,0))
            if result[0] == bits:
                assert bits == (0,0) and not any(approved)
                exceptions += 1
            cases += 1
    assert exceptions == 1
    print("sound status assignments",cases,"agreements",exceptions)

    # Omitting priority allows incompatible guesses to turn on both answers.
    actual = (1,1)
    bank = [(1,0),(0,1)]
    valid = (True,True)
    assert all(not fits(p,actual) for p in bank)
    assert select(bank,(False,False),(False,False)) == actual
    assert consult(bank,valid) == ((1,0),False,False)
    # A false first-level answer also changes what the second word asks.
    assert consult(bank,valid,(True,False),(False,False)) == ((0,1),True,False)
    assert consult(bank,valid,None,(False,False)) == (actual,False,True)
    print("lost without priority",actual,"first enabled",(1,0))


def response_laws():
    # Arbitrary wrong replies at either level. Find an actual discrepancy
    # rather than assuming any smaller prediction is reliable.
    bank = [(1,0),(0,1),(1,None),(None,1)]
    samples, budget = 0, 0
    for observed in product((0,1), repeat=2):
        for valid in product((0,1), repeat=len(bank)):
            if not any(valid) or any(a and fits(p,observed) for p,a in zip(bank,valid)):
                continue
            for replies in product((False,True), repeat=2*len(bank)):
                bit, small, medium = consult(bank,valid,replies[:4],replies[4:])
                assert small or medium or bit != observed
                budget += int(bit == observed)
                samples += 1
    print("hostile calls",samples,"lower error necessary",budget)


def literal(mark, proper, n, j, text):
    region = "0"*j+"1"+"0"*(n-j-1)
    return mark+str(int(not proper))+"1"*n+"0"+region+text


def read_form(z):
    tag, mode = z[:2]
    assert tag=="1"
    n = z.index("0",2)-2
    start = n+3
    v = tuple(map(int,z[start:start+n]))
    return "10"+z[2:start], v, z[start+n:]


def run_bank(truth):
    """Identical public probes, no branch on the erased slot."""
    n = len(truth)
    residue = "11010100101"
    for mode in (0,1):
        inputs = [literal("1", mode, n, j, residue) for j in range(n)]
        clean, masks, tails = zip(*(read_form(w) for w in inputs))
        assert len(set(clean)) == len(set(tails)) == 1
        assert all(sum(x) == 1 for x in zip(*masks))
        assert all(sum(x) == 1 for x in masks)
        calls = []
        common, private = 0, [0]*n
        for j in range(n):
            if j+1 < n:
                calls.append(literal("1",True,n,j,residue))
            transmitted = truth[j] if j+1 < n else common
            common ^= transmitted
            private = [b ^ (r[j] & transmitted) for r,b in zip(masks,private)]
            assert common == sum(private)%2
        assert calls == [literal("1",True,n,j,residue) for j in range(n-1)]
        assert common == 0 and tuple(private) == restored(truth)
    return tuple(private)


def proper():
    # For each even answer table, the first sound proper exclusion would
    # make that table incompatible with the restored proper-mode readings.
    votes, proposals, repairs = 0,0,0
    for n in range(2,9):
        bank = priority(n)
        proper = [p for p in bank if None in p]
        for p in proper:
            assert restored(complete(p)) == complete(p)
            repairs += 1
        for row in product((0,1),repeat=n):
            assert run_bank(row) == restored(row)
            if row != restored(row):
                continue
            votes += 1
            for p in proper:
                if not fits(p,row):
                    assert row != restored(complete(p))
                    proposals += 1
            if row == (0,)*n:
                # All proper candidates disabled. An odd complete pattern can
                # nevertheless be excluded by parity, with first priority.
                outcome, low, mid = consult(bank, (True,)+(False,)*(len(bank)-1))
                assert outcome == bank[0] and outcome != row and not low and not mid
    for n in (17,63,128,513):
        row = tuple(i*i % 7 < 3 for i in range(n))
        assert run_bank(row) == restored(row)
    print("proper completions", repairs, "even tables", votes, "forbidden",proposals)


def pxor(v):
    return sum(v)%2


def local_steps():
    # Gate obligations used in the short implication, exhaustively, without
    # assuming that the private track or its symbolic masks are one-hot.
    trials = 0
    for n in range(2,8):
        for x,y in product(product((0,1),repeat=n), repeat=2):
            for guard in (0,1):
                bits = tuple(a^(guard & b) for a,b in zip(x,y))
                assert pxor(bits) == pxor(x)^(guard & pxor(y))
                # Suppress every output at an odd guard or before a halt.
                enabled = bool(guard and not pxor(bits))
                assert pxor([int(enabled)*b for b in bits]) == 0
                trials += 1
    rng, seen = Random(20261216), 0
    for n in (4,19,79):
        for _ in range(50):
            private = [[rng.getrandbits(1) for _ in range(33)] for _ in range(n)]
            companion = list(map(pxor,zip(*private)))
            # XOR of products with a common head selector has the right
            # companion even on a spurious symbolic multi-head valuation.
            head = [rng.getrandbits(1) for _ in range(33)]
            reduce = lambda r: pxor([s&b for s,b in zip(r,head)])
            assert pxor(list(map(reduce,private))) == reduce(companion)
            seen += 1
    print("private update laws",trials,"multi-head masks",seen)


def scales():
    trials = 0
    for E,k in ((8,1),(9,2),(15,4),(41,12)):
        C = E*k
        # Manifest exponent slack for n=m^(1/(4 C²)), s=m^(1/(2 C²)).
        for a in (2,3,7,11,29,61,113,199):
            bits = 4*C*C*a
            assert a < 2*a
            assert C*(2*a) < C*C*(2*a) < bits
            assert C*C*(2*a) == bits//2
            trials += 1
    print("exponent samples before log factors",trials)


if __name__ == "__main__":
    small_assignment_test()
    response_laws()
    proper()
    local_steps()
    scales()
