"""Keep the original affine arm and add one thick arm disjoint from the join."""

from itertools import count
from linear_positive_triples_on_a_programmable_prism import Split, sorted_row, linear
from hidden_walsh_query_on_the_colored_matched_prism import source as base, parity


def source(m, support, sign, bits):
    if bits < 0:
        raise ValueError("negative multiplicity exponent")
    rows = list(base(m, support, sign))
    labels = count(max(max(r) for r in rows)+1)
    false = rows[0][2]
    off = rows[0][0]
    # Expose the formerly fixed output, with original value zero at the default.
    pbar, p = next(labels), next(labels)
    rows[-1] = (pbar,) + rows[-1][1:]
    zbar, z, thin = next(labels), next(labels), next(labels)
    rows.extend(((zbar, z, false), (off, z, thin), (pbar, p, false)))
    rows.append((pbar, thin, next(labels)) if sign else (zbar, p, next(labels)))
    # The first three rows enforce a unique XOR. The fourth gives the OR.
    negative = rows[1][0]
    for other, pos, _ in rows[2:m+1]:
        u, v, w = next(labels), next(labels), next(labels)
        out = next(labels)
        rows.extend(((negative, u, v), (other, v, w), (next(labels), u, w),
                     (out, u, pos)))
        negative = out
    rows.append((negative, z, next(labels)))
    rows.extend((zbar, next(labels), next(labels)) for _ in range(bits))
    assert len(rows) == 9*m+bits
    return tuple(rows)


def piece(m, support, sign, bits=None):
    inner = Split(source(m, support, sign, m if bits is None else bits)*2).program
    assert linear(inner.circuit().clauses)
    triples = [sorted_row(row, inner.default, inner.marker)
               for part in inner.parts() for row in part]
    second = Split(triples, by_color=True).program
    assert second.advances(3) and linear(second.circuit().clauses)
    holes = tuple(9*i+1 for i in range(m+1))
    touched = [i for cycle in second.cycles() if set(cycle).intersection(holes)
               for i in cycle]
    assert len(touched) == len({i//3 for i in touched}) == 3*len(holes)
    return second, holes


def live(m, a, d, bits, x):
    return ((1 << bits) if x else 0) + int(parity(a, x) == d)
