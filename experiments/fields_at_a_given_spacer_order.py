"""Index shielded native layouts and compute true color Taylor coefficients at arbitrary finite order."""

import argparse
import json
from fractions import Fraction as F

from crossed_control_rows_on_the_xor_path import GAIN, PrintedXorRing
from interior_selector_marginal import IDENTITY, mul, private
from leading_cut_chain import ChainOrder


def first_field(distance):
    if type(distance) is not int or distance < 1:
        raise ValueError("the spacing must be a positive integer")
    return GAIN*F(6, 25)**(distance-1)


def normalize_log(coefficients):
    """Formal log series through the given degree, omitting its constant term."""
    z = [F(v, coefficients[0]) for v in coefficients]
    result = [F(0)]
    for k in range(1, len(z)):
        correction = sum((j*result[j]*z[k-j] for j in range(1, k)), F(0))
        result.append(z[k]-correction/k)
    return result


def color_series(letters, degree, *, probe=None, demand=None):
    """Trace the reduced native integer color matrices, retaining all degrees through the cutoff."""
    n = len(letters)
    if n < 3 or type(degree) is not int or degree < 0 or any(c not in (0, 1) for c in letters):
        raise ValueError("supply a cyclic list of Boolean controls and a nonnegative Taylor order")
    if any(i is not None and i not in range(n) for i in (probe, demand)):
        raise ValueError("the probe and demanded link must lie in the word")
    poly = [IDENTITY]
    zero = [[0]*3 for _ in range(3)]
    for i, c in enumerate(letters):
        field = [sum(row) for row in private(c, i == probe)]
        base = [[3*f]*3 for f in field]
        slope = [[field[u]*(3*int((u-v-int(i == demand)) % 3 == 0) if c else 1)
                  for v in range(3)] for u in range(3)]
        nxt = [mul(m, base) for m in poly]
        if len(nxt) <= degree:
            nxt.append(zero)
        for j in range(1, len(nxt)):
            a = mul(poly[j-1], slope)
            nxt[j] = [[x+y for x, y in zip(row, diff)] for row, diff in zip(nxt[j], a)]
        poly = nxt
    result = [sum(m[i][i] for i in range(3)) for m in poly]
    return result+[0]*(degree+1-len(result))


def shielded_order(signs, preferred, degree, repeats, coupling):
    """For any free cycle use a preferred Boolean value, or None to leave it unmarked."""
    if type(degree) is not int or degree < 1:
        raise ValueError("at least one retained spacer coefficient is required")
    ring = PrintedXorRing(6*(1+len(signs)), repeats, coupling)
    return ChainOrder(ring, signs, shield=degree+1, preferred=preferred)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', required=True, type=int)
    parser.add_argument('--signs', required=True, help='one 0/1 target per signed chain edge')
    parser.add_argument('--preferred', required=True, help='one 0, 1 or . per cycle')
    parser.add_argument('--repeat', type=int, help='work repeats, divisible by twice the shielding distance')
    parser.add_argument('--coupling', type=int, default=190)
    parser.add_argument('--row', type=int, action='append', default=[])
    parser.add_argument('--matchings', action='store_true')
    args = parser.parse_args()
    v = tuple(None if b == '.' else int(b) for b in args.preferred)
    signs = tuple(map(int, args.signs))
    unit = 2*(args.order+1)
    if args.order < 1:
        parser.error("choose a positive retained order")
    repeats = args.repeat if args.repeat is not None else unit*((200000*(args.order+1)+unit-1)//unit)
    layout = shielded_order(signs, v, args.order, repeats, args.coupling)
    ring = layout.ring
    out = dict(private_rows=ring.total, path_sites=ring.sites, demand_after=layout.demand_after,
               first_new_field=str(first_field(args.order+1)),
               rows=[(i, ring.row(layout.original(i))) for i in args.row])
    if args.matchings:
        out['opposed_matchings'] = layout.matchings()
    print(json.dumps(out))


if __name__ == "__main__":
    main()
