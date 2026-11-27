"""Exact checks on a folded Not-2 test and on lifting prescribed parity exceptions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def folded_spin(table, query, width):
    half = 1 << (width-1)
    if query >= half:
        return -folded_spin(table, query ^ (2*half-1), width)
    return 1 - 2*((table >> query) & 1)


def distribution():
    # Projection j -> j//2, two fibres, delta=1/4. Reset choices have weights 6,1,1.
    law = Counter()
    for x, initial in product(range(4), range(16)):
        target = 0
        for j in range(4):
            target |= (1 ^ ((initial >> j) & 1) ^ ((x >> (j//2)) & 1)) << j
        for resets in product((-1, 0, 1), repeat=2):
            y, z, weight = initial, target, 1
            for i, offset in enumerate(resets):
                if offset == -1:
                    weight *= 6
                else:
                    j = 2*i + offset
                    pin = ((x >> i) & 1) << j
                    y, z = (y & ~(1 << j)) | pin, (z & ~(1 << j)) | pin
            law[x, y, z] += weight
    return law


def moment_checks():
    law = distribution()
    total = sum(law.values())
    collision = sum(w for (x, y, z), w in law.items() if y ^ z in (0, 15))
    assert 0 < collision < total and Fraction(collision,total) <= 2*Fraction(3,4)**2
    for left, right in product(range(4), range(256)):
        signed = Counter()
        visible = Counter()
        for (x,y,z), weight in law.items():
            values = (folded_spin(left,x,2), folded_spin(right,y,4), folded_spin(right,z,4))
            signed[values] += weight
            if y ^ z not in (0, 15):
                visible[values] += weight
        unary = [sum(v[i]*w for v,w in signed.items()) for i in range(3)]
        pairs = [sum(v[i]*v[j]*w for v,w in signed.items()) for i,j in combinations(range(3),2)]
        assert unary == [0,0,0] and max(map(abs,pairs))*4 <= total
        for counts in (signed, visible):
            scale = sum(counts.values())
            loss = Fraction(sum(w for v,w in counts.items() if v.count(-1)==2), 3*scale)
            error = Fraction(sum(w for v,w in counts.items() if v.count(-1)%2==0), scale)
            low = sum(w*(sum(v)+sum(v[i]*v[j] for i,j in combinations(range(3),2)))
                      for v,w in counts.items())
            assert loss - error/4 == Fraction(-low,24*scale)
            allowed = Fraction(1,32)
            if counts is visible:
                allowed += Fraction(collision, 3*total)
            assert abs(loss - error/4) <= allowed

    for a,b in product(range(2),range(4)):
        counts = Counter()
        for (x,y,z), w in law.items():
            t = ((x >> a) & 1) + ((y >> b) & 1) + ((z >> b) & 1)
            counts[t] += w
        error = Fraction(counts[0]+counts[2],total)
        loss = Fraction(counts[2],3*total)
        matched = int(a==b//2)
        r = Fraction(1,8)
        assert error == (1-(1-r)*matched)/2
        assert loss == (1-matched)*(3-r)/24
    return Fraction(collision,total)


def solve(equations):
    basis = {}
    for mask, bit in equations:
        while mask:
            pivot = mask.bit_length()-1
            if pivot not in basis:
                basis[pivot] = (mask,bit)
                break
            row, value = basis[pivot]
            mask, bit = mask ^ row, bit ^ value
        if not mask and bit:
            return None
    word = 0
    for pivot,(mask,bit) in sorted(basis.items()):
        word |= (bit ^ ((word & mask).bit_count() % 2)) << pivot
    return word


def local_weights(blocks, word):
    return [sum(((word >> i) & 1) ^ ((corner >> j) & 1) for j,i in enumerate(sites))
            for sites,corner in blocks]


def lift(blocks, errors):
    equations = []
    for index, (sites, corner) in enumerate(blocks):
        miss = errors >> index & 1
        equations.append((sum(1<<i for i in sites),1 ^ (corner.bit_count()%2) ^ miss))
        if miss:
            equations.extend((1<<i, corner >> j & 1) for j,i in enumerate(sites))
    return solve(equations)


def lifting_checks():
    rng = Random(2000)
    count = 0
    for _ in range(24):
        sites = list(combinations(range(7),3))
        blocks = [(s, rng.randrange(8)) for s in rng.sample(sites,7)]
        witnesses = {}
        for word in range(128):
            weights = local_weights(blocks,word)
            if 2 not in weights:
                h = sum((v==0) << i for i,v in enumerate(weights))
                witnesses.setdefault(h,set()).add(word)
        for h in range(128):
            recovered = lift(blocks,h)
            if h in witnesses:
                assert recovered in witnesses[h]
            else:
                assert recovered is None
            count += 1
    return count


def stop_controls():
    # Conditional on a scope with k minuses in the word, exactly this many
    # forbidden corners match; the fraction of same-parity corners is separate.
    matched = [2,3,0,5]
    same = [2,14,2,14]
    for n in (5, 17, 41, 101):
        for t in range(n+1):
            hist = [comb(t,k)*comb(n-t,3-k) for k in range(4)]
            mass = 16 * comb(n,3)
            v = Fraction(sum(a*b for a,b in zip(hist,matched)), mass)
            e = Fraction(sum(a*b for a,b in zip(hist,same)), mass)
            p = Fraction(n-2*t,n)
            iid = (1+Fraction(3,4)*p*p*(1-p))/8
            assert abs(v-iid) <= Fraction(3,n)
            assert e >= Fraction(1,8)
            if t==0:
                assert e == v == Fraction(1,8)


if __name__ == "__main__":
    collision = moment_checks()
    lifts = lifting_checks()
    stop_controls()
    print(f"1024 folded proofs, collision mass {collision}, 8 label pairs, "
          f"{lifts} exact syndrome lifts, 168 stop-family weight classes")
