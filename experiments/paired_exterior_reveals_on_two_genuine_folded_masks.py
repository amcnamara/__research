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


def connected_charts(frames, cores, copies):
    """Join genuine moving domains over a fixed second question with signed supported rows."""
    from connected_five_clause_folded_sat_fixture import old_chain, path_charts

    old = tuple(tuple(map(abs,clause)) for clause in old_chain(cores))
    charts = path_charts(cores,old_source=old)
    count = len(charts)
    packet = []
    for i in range(count):
        for frame in frames:
            translated = tuple((1 if v>0 else -1)*(90*i+abs(v)) for v in frame)
            packet.append((translated,copies))
    fresh = 90*count+1
    for i,(left,right) in enumerate(zip(charts,charts[1:])):
        assert set(left) & set(right)
        indices = []
        rows = []
        for j in range(30):
            # Both masks occur at this chart. Use first the nonzero frozen-bit mask.
            # The first two slots retain a previously numbered B site on opposite charts.
            if j < 2:
                first = 90*(i+j)+61+j
                first_index = 61+j
            else:
                first = fresh
                fresh += 1
                first_index = 100+100*(i%2)+2*j
            second = fresh
            fresh += 1
            indices.extend((first_index,101+100*(i%2)+2*j))
            rows.append((first,-second if j<15 else second))
        assert len(set(indices)) == len(indices) == 60
        for variant in range(4):
            frame = tuple((-v if j<2 and (variant>>j)&1 else v)
                          for j,row in enumerate(rows) for v in row)
            packet.extend(((frame,1),(tuple(-v for v in frame),1)))
    return tuple(packet), charts
