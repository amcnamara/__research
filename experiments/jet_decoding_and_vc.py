"""Finite controls for the three-line fusion decoder and the VC-period minor."""
from itertools import combinations, product
from random import Random


def fuse(values, basis):
    a, b = basis
    out = 0
    if all(x in (a, a ^ b) for x in values):
        out ^= a
    if all(x in (b, a ^ b) for x in values):
        out ^= b
    return out


def decode(site_lines, h):
    first = [fuse(site_lines[i:i+h], (1, 2)) for i in range(0, len(site_lines), h)]
    return fuse(first, (1, 3))


def decoder_tests():
    count = 0
    for d in range(1, 4):
        h = d + 1
        for center in (1, 2, 3):
            assert decode([center] * h**2, h) == center
            for k in range(d + 1):
                for indices in combinations(range(h**2), k):
                    for errors in product(set(range(4)) - {center}, repeat=k):
                        x = [center] * h**2
                        for i, val in zip(indices, errors):
                            x[i] = val
                        assert decode(x, h) in (0, center)
                        count += 1
    return count


def top_witnesses(rng):
    cnt = 0
    for _ in range(250):
        patterns = [rng.choice((1, 2, 3)) for _ in range(2)]
        terms = {tuple(sorted(rng.sample(range(22), rng.randrange(3)))) for _ in range(30)}
        top = max(terms, key=len)
        retained = set(top)
        h = 3
        packets = []
        for group in (range(11), range(11, 22)):
            use = [i for i in group if i not in retained]
            packets.append(use[:h*h])
            retained.update(use[h*h:])
        for deviation in terms:
            coeff = 1
            for c, packet in zip(patterns, packets):
                comp = 2 if c == 1 else 1
                out = decode([comp if i in deviation else c for i in packet], h)
                assert out in (c, 0)
                coeff &= int(out != 0)
            if set(deviation) & retained == set(top):
                assert deviation == top and coeff == 1
        cnt += 1
    return cnt


def vc_runs():
    checks = 0
    for length in range(1, 13):
        for w in product((0, 1), repeat=length):
            runs = 1 + sum(a != b for a, b in zip(w, w[1:]))
            for k in range(1, min(length, 4) + 1):
                if runs < 2 * k:
                    continue
                pats = {tuple(w[i] for i in s) for s in combinations(range(length), k)}
                assert len(pats) == 2**k
                checks += 1
    for k in range(1, 5):
        for size in range(1, 8):
            for interval in product((0, 1), repeat=size):
                block = interval * (2*k)
                if len(set(interval)) > 1:
                    assert 1 + sum(a != b for a, b in zip(block, block[1:])) >= 2*k
    return checks


if __name__ == '__main__':
    print('three-line decoder perturbations', decoder_tests())
    print('reserved top coefficient checks', top_witnesses(Random(3021017)))
    print('ordered trace and run checks', vc_runs())
