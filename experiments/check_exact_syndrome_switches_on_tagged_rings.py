"""Integer amplitude checks of an exact private change on nonexchangeable signs."""

from itertools import combinations
from math import comb
from random import Random

from tagged_rings_for_exact_affine_prism_switches import (
    TaggedRing, parity, sites, small_masks,
)


def walsh(rows):
    out = [v[:] for v in rows]
    width = 1
    while width < len(out):
        for i in range(0, len(out), 2*width):
            for j in range(i, i+width):
                x, y = out[j], out[j+width]
                out[j] = [a+b for a, b in zip(x, y, strict=True)]
                out[j+width] = [a-b for a, b in zip(x, y, strict=True)]
        width *= 2
    return out


def mix(row, step):
    """One unnormalized public Hadamard and an integral permutation."""
    bit = 1 << (step % 4)
    return [row[i & ~bit]+(-1 if i & bit else 1)*row[i | bit]
            for i in ((3*j+step)%16 for j in range(16))]


def literal_call(rows, addresses, step, ring, h):
    output = []
    for seed, row in enumerate(rows):
        word = ring.file(seed, h)
        amplitudes = mix(row, step)
        output.append([a*(-1 if (word >> j) & 1 else 1)
                       for a, j in zip(amplitudes, addresses, strict=True)])
    return output


def syndrome_call(rows, addresses, step, ring):
    mixed = [mix(row, step) for row in rows]
    columns = (*ring.columns, 0)
    return [[mixed[s^columns[j]][lane] for lane, j in enumerate(addresses)]
            for s in range(len(mixed))]


def coherent(ring):
    rng = Random(139331)
    size = 1 << ring.seed_bits
    count = 0
    for _ in range(5):
        row = [rng.randrange(-5, 6) for _ in range(16)]
        official = [[[x for x in row] for _ in range(size)] for _ in (0, 1)]
        # Drop the common normalization. Walsh-inverting a delta yields all ones.
        private = [row[:]]+[[0]*16 for _ in range(size-1)]
        for step in range(ring.t+4):
            addresses = [rng.randrange(ring.order+1) for _ in range(16)]
            if step < ring.t:
                private = syndrome_call(private, addresses, step, ring)
            if step == ring.t:
                switched = []
                for h in (0, 1):
                    new = [[a*(-1 if h and ring.phase_bit(s) else 1) for a in v]
                           for s, v in enumerate(private)]
                    switched.append(walsh(new))
                    assert switched[h] == official[h]
            for h in (0, 1):
                official[h] = literal_call(official[h], addresses, step, ring, h)
                if step < ring.t:
                    observed = walsh(official[h])
                    assert all(all(x*size*(-1 if h and ring.phase_bit(s) else 1) == y
                                   for x, y in zip(private[s], observed[s], strict=True))
                               for s in range(size))
                else:
                    switched[h] = literal_call(switched[h], addresses, step, ring, h)
                    assert switched[h] == official[h]
                count += size*len(row)
    return count


def exhaustive(ring):
    buckets = {}
    masks = tuple(small_masks(ring.order, ring.t))
    for e in masks:
        s = ring.syndrome(e)
        val = parity(e & ring.offset)
        assert val == ring.phase_bit(s)
        buckets.setdefault(s, []).append(e)
    assert max(map(len, buckets.values())) > 1
    for s in range(1 << ring.seed_bits):
        answer = ring.representative(s)
        assert (answer is not None) == (s in buckets)
        if answer is not None:
            assert answer in buckets[s]
    bad = min(e.bit_count() for e in range(1 << ring.order)
              if parity(e & ring.offset) and ring.syndrome(e) == 0)
    assert bad == ring.length
    x, y = ring.cut_words()
    assert sorted([x.bit_count(), y.bit_count()]) == [ring.t, ring.t+1]
    left = [ring.file(i, 0) for i in range(1 << ring.seed_bits)]
    right = [ring.file(i, 1) for i in range(1 << ring.seed_bits)]
    assert all(parity((x^y) & w) == h for h, law in enumerate([left, right]) for w in law)
    assert len(set(ring.columns)) == ring.order
    assert min(w.bit_count() for w in left if w) > 2
    for i, j in combinations(range(ring.order), 2):
        assert any((w ^ (1 << i) ^ (1 << j)) not in left
                   for w in left if parity(w & ((1 << i) | (1 << j))))
    print("Length, positions, masks, reached, multiple, odd minimum, illegal pair",
          ring.length, ring.order, len(masks), len(buckets),
          sum(len(v) > 1 for v in buckets.values()), bad, x, y)


def tag_reduction():
    # A general binary tag list. The last component need not be an independent unit.
    tests = reachable = 0
    for k in (1, 2):
        for count in range(1, 5):
            for tags in combinations(range(1, 8), count):
                ring = TaggedRing(2*k+1, (0, *tags))
                p = (1 << k)-1
                allowed = {ring.syndrome(e) for e in small_masks(ring.order, k)}
                hidden = {0}
                for mask in small_masks(count, k):
                    z = 0
                    for j in sites(mask):
                        z ^= tags[j]
                    hidden.add(z)
                boundary = ring.syndrome(p)
                for value in range(1 << max(tags).bit_length()):
                    s = boundary | (value << (2*k))
                    assert ring.phase_bit(s) == 1
                    assert (s in allowed) == (value in hidden)
                    tests += 1
                    reachable += (s in allowed)
    print("Arbitrary tags, syndrome tests and reachable", tests, reachable)


def growing():
    rng = Random(9673)
    ring = TaggedRing(257, (0, *(1 << i for i in range(64))))
    different = surviving = 0
    for _ in range(300):
        original = sum(1 << i for i in rng.sample(range(ring.order), ring.t))
        syndrome = ring.syndrome(original)
        decoded = ring.representative(syndrome)
        assert parity(decoded & ring.offset) == parity(original & ring.offset)
        different += decoded != original
        # A fixed linear section taking layer zero to zero can get the sign wrong.
        surviving += ring.phase_bit(syndrome)
    assert different == 300 and 0 < surviving < different
    print("Growing length, columns, seed bits, t, log2 mask floor, nonoriginal, linear failures",
          ring.length, ring.order, ring.seed_bits, ring.t,
          comb(ring.order, ring.t).bit_length()-1, different, surviving)


if __name__ == "__main__":
    for item in (TaggedRing(5, (0, 1)), TaggedRing(5, (0, 1, 2)), TaggedRing(7, (0, 1))):
        exhaustive(item)
        print("Integer interleaved amplitudes", coherent(item))
    tag_reduction()
    growing()
