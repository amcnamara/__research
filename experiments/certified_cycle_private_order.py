"""Check deterministic selector-equality buffers and marked trailing clauses on a cycle."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import isqrt

from interior_selector_marginal import A, IDENTITY, W, mul, power, private, trace_chain
from permuted_cycle_body_edges import even_block, form
from physical_cycle_histogram_scores import raw_bridge
from physical_cycle_wall_locations import packet
from sampler_local_views import mgg_edges


BITS = (0, 1)


def spectral(spacer):
    q = W**spacer
    b = (W*q-1)//3
    lam = (Decimal(5*b+3)+Decimal((3*b+1)**2+16*b*b).sqrt())/2
    ratio = 2*(lam-1)/(lam-2)
    gap = (ratio-2)*(A*(ratio-2)+ratio)/((1+2*ratio)*(A*(1+2*ratio)+1))
    lower = Decimal(12)/(35*(7*A+1)*W*q)
    assert 2 < ratio < 3 and lower <= gap < 1
    return lam, ratio, gap


def spectral_controls():
    checked = 0
    with localcontext() as ctx:
        ctx.prec = 160
        for k in (1, 2, 4, 6):
            letters = [mul(private(c), raw_bridge(k)) for c in BITS]
            lam, ratio, gap = spectral(k)
            (a, b), (c, d) = even_block(letters[1])
            left, right = (Decimal(c), lam-a), (Decimal(b), lam-a)
            norm = sum(l*r for l, r in zip(left, right))
            first = form(even_block(letters[0]), left, right)/norm
            second = form(even_block(power(letters[0], 2)), left, right)/norm
            assert abs(second/first**2-1-gap) < Decimal(10)**-146
            # Raw Perron projection is a positive diagonal conjugate of pp^T.
            field = [Decimal(v).sqrt() for v in (1, 2, 2)]
            p = [Decimal(1), ratio/field[1], ratio/field[2]]
            sq_norm = sum(v*v for v in p)
            projector = [[field[i]*p[i]*p[j]/(field[j]*sq_norm) for j in range(3)] for i in range(3)]
            for length in (1, 2, 3, 4):
                mat = power(letters[1], length)
                for i, j in product(range(3), repeat=2):
                    error = abs(Decimal(mat[i][j])/(lam**length*projector[i][j])-1)
                    assert error <= 10*(2/lam)**length
                    checked += 1
    return checked


def order_blocks(n, a, coupling, buffer):
    """Public labels for the construction, with work directions indexed by the trailing site."""
    side = isqrt(3*n-1)+1
    passive_labels = [(kind, i, j) for kind, size in (("pin", n), ("reward", side**2))
                      for i in range(size) for j in range(a)]
    equality_labels = [("eq", i, direction, j) for i, _ in enumerate(mgg_edges(side))
                       for direction in BITS for j in range(a*coupling)]
    units = []
    for i in range(n):
        for direction in BITS:
            for row in range(5):
                labels = [("gate", i, direction, row, j) for j in range(a)]
                if i % 8 == 2 and i//8 < n//8 and direction == 0 and row == 4:
                    units.append(tuple(labels[:2]))
                    labels = labels[2:]
                units.extend((label,) for label in labels)
    units.append((("probe",),))
    assert len(equality_labels) >= len(units)*buffer
    blocks = [(unit, equality_labels[i*buffer:(i+1)*buffer]) for i, unit in enumerate(units)]
    blocks[-1][1].extend(equality_labels[len(units)*buffer:]+passive_labels)
    flattened = [label for unit, gap in blocks for label in (*unit, *gap)]
    expected = 10*a*n + len(equality_labels)+len(passive_labels)+1
    assert len(flattened) == len(set(flattened)) == expected
    return blocks


def homogeneous_trace(x, blocks, spacer):
    letters = [mul(private(c), raw_bridge(spacer)) for c in BITS]
    pr = mul(private(1, probe=True), raw_bridge(spacer, 1))
    lengths = {len(buffer) for _, buffer in blocks}
    powers = {b: power(letters[1], b) for b in lengths}
    # Units from one logical gate are consecutive, so the private gate bit can
    # be summed exactly before multiplying by the following logical gate.
    packet_tables = []
    current = None
    acc = None
    for unit, buffer in blocks:
        label = unit[0]
        if label == ("probe",):
            assert acc is not None
            packet_tables.append([[acc[0][i][j]+acc[1][i][j] for j in range(3)] for i in range(3)])
            packet_tables.append(mul(pr, powers[len(buffer)]))
            break
        _, v, direction, row, _ = label
        if current != (v, direction):
            if acc is not None:
                packet_tables.append([[acc[0][i][j]+acc[1][i][j] for j in range(3)] for i in range(3)])
            current = v, direction
            acc = [IDENTITY, IDENTITY]
        left, right = x[(v-1) % len(x)], x[v]
        first, tail = (1-left, right) if not direction else (left, 1-right)
        for gate in BITS:
            truth = packet(1, gate, first, tail)[row]
            unit_mat = power(letters[truth], len(unit))
            acc[gate] = mul(mul(acc[gate], unit_mat), powers[len(buffer)])
    return trace_chain(packet_tables)


def literal_pairs():
    count = 0
    with localcontext() as ctx:
        ctx.prec = 110
        for n, a, j, b, spacer in ((8, 2, 4, 3, 1), (8, 3, 5, 4, 2), (16, 2, 4, 3, 2)):
            blocks = order_blocks(n, a, j, b)
            lam, _, gap = spectral(spacer)
            for extra in ((), (0,), (7,)):
                marked, ordinary = [1]*n, [1]*n
                marked[2], ordinary[5] = 0, 0
                for pos in extra:
                    marked[pos] = ordinary[pos] = 0
                physical = F(homogeneous_trace(marked, blocks, spacer), homogeneous_trace(ordinary, blocks, spacer))
                measured = Decimal(physical.numerator)/Decimal(physical.denominator)
                error = 10*(2/lam)**b
                inflation = ((1+error)/(1-error))**len(blocks)
                assert (1+gap/2)/inflation <= measured <= (1+gap/2)*inflation
                assert measured > 1
                count += 1
    return count


def scalar_records(n, r, excess):
    t = 2*r/(1+r*r)
    bias = 1+excess/2
    aligned = 1+excess*r*r/(1+r*r)
    marked = [i+2 for i in range(0, 8*(n//8), 8)]
    ratios = {}
    checks = 0
    for x in product(BITS, repeat=n):
        walls = sum(x[i-1] != x[i] for i in range(n))
        weight = t**walls
        for v in marked:
            if not x[v]:
                weight *= bias if x[v-1] else aligned
        record = list(x)
        marked_zeros = 0
        for v in marked:
            w = v+3
            if x[v] != x[w] and all(x[j] == 1 for j in (v-1, v+1, w-1, w+1)):
                record[v] = record[w] = 2
                marked_zeros += int(not x[v])
        key = tuple(record)
        normalized = weight/bias**marked_zeros
        # Every record must retain one wall/ones histogram and identical
        # scalar baseline through independent changes of its orientations.
        if key in ratios:
            assert ratios[key] == (walls, sum(x), normalized)
            checks += 1
        else:
            ratios[key] = (walls, sum(x), normalized)
    return checks


if __name__ == "__main__":
    matrices = spectral_controls()
    literal = literal_pairs()
    records = sum(scalar_records(n, F(2, 7), F(1, 11)) for n in (8, 16))
    with localcontext() as ctx:
        ctx.prec = 80
        gaps = [spectral(k)[2] for k in (1, 2)]
    print(f"Checked {matrices} true-run matrix entries, {literal} literal marked/unmarked pairs, "
          f"and {records:,} equal-histogram orientation comparisons.")
    print("Double-unit excess at K=1 and K=2:", *(f"{g:.10E}" for g in gaps))
