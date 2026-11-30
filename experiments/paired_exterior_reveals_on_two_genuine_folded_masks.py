"""Build proper folded two-mask packets whose numbered exterior order is trapped."""

from random import Random

from fixing_numbered_sat_exteriors_by_the_paired_native_mean import paired_price
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows


def nonnegative_balance(differences, rng):
    """Assign signs to make the sum nonnegative and at most the largest input magnitude."""
    order = list(range(len(differences)))
    rng.shuffle(order)
    order.sort(key=lambda i: -abs(differences[i]))
    total = 0
    swaps = [0] * len(order)
    for i in order:
        d = differences[i]
        plus, minus = abs(total+d), abs(total-d)
        swap = rng.randrange(2) if plus == minus else int(minus < plus)
        swaps[i] = swap
        total += -d if swap else d
    if total < 0:
        swaps = [1-s for s in swaps]
        total = -total
    assert total <= max(map(abs,differences), default=0)
    return swaps, total


def slot_shape(first, second):
    edges = [((-1 if a else 1)*(j+1), (-1 if b else 1)*(31+j))
             for j,(a,b) in enumerate(zip(first,second,strict=True))]
    return tuple(edges[:15]), tuple(edges[15:])


def difference(first, second, pins, site):
    shape = slot_shape(first,second)
    return paired_price(shape,pins | {site:1}) - paired_price(shape,pins | {site:0})


def balanced_frames(pairs, seed=39071):
    """Choose signed records so every revealed physical zero has smaller or equal paired price."""
    if pairs < 1:
        raise ValueError("at least one duplicate pair is required")
    rng = Random(seed)
    first = [[0]*30 for _ in range(pairs)]
    unused = [0]*30
    gains = []
    for j in range(30):
        pins = dict.fromkeys(range(1,j+1),0)
        deltas = [difference(row,unused,pins,j+1) for row in first]
        swaps, imbalance = nonnegative_balance(deltas,rng)
        # Each of the two indexed first sites gets one copy of each record.
        gains.append(2*imbalance)
        for row,swap in zip(first,swaps):
            row[j] = swap

    seconds = [[[0]*30,[0]*30] for _ in range(pairs)]
    for j in range(30):
        pins = dict.fromkeys(range(1,31+j),0)
        deltas = []
        for row,(a,b) in zip(first,seconds):
            # Second signs at this slot are opposite in the two copies.
            b[j] = 1
            deltas.append(difference(row,a,pins,31+j) + difference(row,b,pins,31+j))
        swaps, imbalance = nonnegative_balance(deltas,rng)
        gains.append(imbalance)
        for (a,b),swap in zip(seconds,swaps):
            a[j], b[j] = swap, 1-swap

    frames = []
    for row,pair in zip(first,seconds):
        for other in pair:
            literals = []
            for j,(s,t) in enumerate(zip(row,other)):
                phase = s ^ t ^ (j < 15)
                a,b = 2*j+1+phase, 61+j
                literals.extend((-a if s else a, -b if t else b))
            frame = tuple(literals)
            frames.extend((frame,tuple(-v for v in frame)))
    return tuple(frames), tuple(gains)


def ordered_packet(frames, copies=1):
    """Use the original numbering and replicate each ordered signed prototype."""
    return tuple(ordinary_rows(tuple(enumerate(frame for frame in frames for _ in range(copies)))))
