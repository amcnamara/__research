"""Survival moments of Fourier rows and uniformly anchored classical constraints."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def parity(x):
    return x.bit_count() % 2


def fourier(f):
    law=Counter()
    for z in range(len(f)):
        amps=Counter()
        for x,label in enumerate(f):
            amps[label] += (-1)**parity(z & x)
        law[z]=Q(sum(v*v for v in amps.values()),len(f)**2)
    return law


def checks():
    fixed=[[int(x==j) for x in range(8)] for j in range(8)]
    fixed.extend([[(5*x*x + j*x + (x >> 1))%4 for x in range(8)] for j in range(8)])
    count=0
    for f in fixed:
        n=len(f)
        labels=1 << max(f).bit_length()
        q=fourier(f)
        c=[Q(sum(f[x]==f[x ^ s] for x in range(n)),n) for s in range(n)]
        for s,t in product(range(n),repeat=2):
            quantum=sum(p for z,p in q.items() if not parity(s & z) and not parity(t & z))
            classical=Q(sum(parity(a & (f[x]^f[x ^ s]))==0 and
                            parity(a & (f[x]^f[x ^ t]))==0 for x,a in product(range(n),range(labels))), n*labels)
            assert classical == quantum == (1+c[s]+c[t]+c[s ^ t])/4
            count+=1
        if sum(f)==1 and max(f)==1:
            success_q=sum(p/Q(sum(not parity(z&s) for s in range(n))) for z,p in q.items())
            success_b=sum(Q(1,sum(not parity(a & (f[x]^f[x ^ s])) for s in range(n)))
                          for x,a in product(range(n),range(2)))/(2*n)
            assert (success_q,success_b)==(Q(39,256),Q(3,16))
    return count


def quadratic():
    cases=0
    for bits in range(256):
        # Use binary XOR, componentwise, for outputs guaranteed quadratic.
        f=[(((x & 3)==3) ^ (parity((bits&7) & x))) +
           2*(((x & 6)==6) ^ parity(((bits >> 3)&7) & x) ^ (((bits>>6)&1) and (x&5)==5))
           for x in range(8)]
        law=fourier(f)
        generated=Counter()
        for a in range(4):
            phase=[parity(a & y) for y in f]
            rad={}
            for h in range(8):
                vals={phase[x]^phase[x^h] for x in range(8)}
                if len(vals)==1:
                    rad[h]=vals.pop()
            support=[z for z in range(8) if all(parity(z&h)==v for h,v in rad.items())]
            for z in support:
                generated[z]+=Q(1,4*len(support))
        assert generated==law
        cases+=1
    return cases


def field_multiply(x, y):
    """GF(16), with modulus t^4+t+1."""
    total = 0
    while y:
        if y & 1:
            total ^= x
        x <<= 1
        if x & 16:
            x ^= 0b10011
        y >>= 1
    return total


def xor_cube_generator(length):
    """Exact multiplicities of three independent small-bias finite-field draws."""
    base = Counter()
    for point, mask in product(range(16), repeat=2):
        vector = 0
        power = 1
        for i in range(length):
            vector |= parity(mask & power) << i
            power = field_multiply(power, point)
        base[vector] += 1
    result = Counter({0: 1})
    for _ in range(3):
        following = Counter()
        for x, nx in result.items():
            for y, ny in base.items():
                following[x ^ y] += nx * ny
        result = following
    assert sum(result.values()) == 256 ** 3
    return result


def projected_row_atoms():
    """Compare exact product Fourier rows to anchored signed affine events."""
    first = [int(x == 7) + 2 * (parity(x & 3) ^ int(x & 6 == 6)) for x in range(8)]
    second = [int(x == 6) + 2 * (parity(x & 5) ^ int(x & 3 == 3)) for x in range(8)]
    first_rows, second_rows = fourier(first), fourier(second)
    generator = xor_cube_generator(9)
    max_generator_error = Q(0)
    checked = 0
    for forms in ((0b101011, 0b110101, 0b010111),
                  (0b101011, 0b110101, 0b011110)):
        direct = Counter()
        for z, w in product(range(8), repeat=2):
            projected = sum(parity((z | (w << 3)) & form) << i for i, form in enumerate(forms))
            direct[projected] += first_rows[z] * second_rows[w]
        offsets = []
        for ell in range(8):
            combined = 0
            for i, form in enumerate(forms):
                if ell & (1 << i):
                    combined ^= form
            offsets.append((combined & 7, combined >> 3))
        # The anchored event is evaluated once per seed. Output masks are an
        # independent exhaustive check of its common-zero character expansion.
        accepted_inputs = []
        for seed in range(512):
            ell, x, y = seed & 7, (seed >> 3) & 7, seed >> 6
            dx, dy = offsets[ell]
            differences = (first[x] ^ first[x ^ dx]) | ((second[y] ^ second[y ^ dy]) << 2)
            sign_sum = sum((-1) ** parity(a & differences) for a in range(16))
            assert sign_sum == 16 * int(differences == 0)
            if differences == 0:
                accepted_inputs.append(seed)
        anchored = {}
        for value in range(8):
            signed = [(-1) ** parity(value & seed & 7) for seed in accepted_inputs]
            anchored[value] = Q(sum(signed), 512)
            pseudo = Q(sum(generator[seed] * sign for seed, sign in zip(accepted_inputs, signed)), 256 ** 3)
            assert anchored[value] == direct[value]
            max_generator_error = max(max_generator_error, abs(pseudo - direct[value]))
            checked += 1

        def walk_passes(y):
            a, b, c = y & 1, (y >> 1) & 1, y >> 2
            left = (0, 1, 2, 1)[a + 2*b]
            shared = (2, 0, 1, 2)[b + 2*c]
            right = (2, 2, 0, 1)[(a ^ 1) + 2*c]
            return left != shared and right >= shared

        from_anchors = sum(p for y, p in anchored.items() if walk_passes(y))
        from_rows = Q(0)
        for z, w in product(range(8), repeat=2):
            form_values = sum(parity(form & (z | (w << 3))) << i for i, form in enumerate(forms))
            if walk_passes(form_values):
                from_rows += first_rows[z] * second_rows[w]
        assert 0 < from_anchors == from_rows < 1
    assert 0 < max_generator_error < Q(1, 16)
    return checked, max_generator_error


if __name__=='__main__':
    print('matching classical and quantum two-shift probabilities', checks())
    print('quadratic vector fingerprint laws', quadratic())
    atoms, error = projected_row_atoms()
    print(f'{atoms} dense cross-row cubic affine event masses, 2 walk readouts, max finite PRG error {error}')
