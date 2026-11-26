"""Check the Whitehead longitude word, actual peripheral counts, and both decoders."""

from collections import Counter
from itertools import product

from cable_field_filters import torus_representations
from unmarked_icosahedral_fillings import powers, table


def pattern_table(group, cyclic, one):
    result = Counter()
    involutions = [x for x in range(60) if len(cyclic[x]) == 2]
    for x, y in product(involutions, range(60)):
        yi = cyclic[y][-1]
        # The full preferred-longitude word in the published link presentation.
        word = (x, yi, cyclic[x][-1], y, cyclic[x][-1], yi, x, y)
        meridian = one
        for symbol in word:
            meridian = group[meridian][symbol]
        if group[meridian][y] == group[y][meridian]:
            result[meridian, y] += 1
            if meridian != one:
                assert group[group[x][y]][x] == yi
    assert result[one, one] == 15
    for (m, l), size in result.items():
        if m != one:
            assert len(cyclic[m]) in (3, 5)
            assert cyclic[l][4 % len(cyclic[l])] == m
            assert size == len(cyclic[m])
    assert sum(v for (m,l),v in result.items() if m != one) == 180
    return result


def convolve(left, right, group):
    counts = Counter()
    for l, n in left.items():
        for h, k in right.items():
            counts[group[l][h]] += n*k
    return counts


def reverse_longitudes(row, cyclic):
    return {cyclic[l][-1]: n for l, n in row.items()}


def counts_for_cap(source_hist, cap_count, torus_rows, group, cyclic, one, pattern):
    knot_total = cover_total = 0
    for m, options in torus_rows.items():
        order = len(cyclic[m])
        row = Counter(l for x,y,l in options)
        cap = convolve(row, reverse_longitudes(row, cyclic), group)
        if order == 3:
            assert tuple(cap[c] for c in cyclic[m]) == (37, 6, 6)
            source = dict(zip(cyclic[m], source_hist))
        else:
            source = {one:1}
        if order == 5:
            assert row == {one:6}
        companion = convolve(source, reverse_longitudes(source, cyclic), group)
        for _ in range(cap_count):
            companion = convolve(companion, cap, group)
        knot_total += sum(count*pattern[m,l] for l,count in companion.items())
        doubled_row = convolve(companion, companion, group)
        cover_total += sum(count for l,count in doubled_row.items()
                           if group[m][group[l][l]] == one)
    return knot_total, cover_total


def main():
    _, _, group, one = table()
    cyclic = powers(group, one)
    pattern = pattern_table(group, cyclic, one)
    rows = torus_representations(2, 5, group, cyclic, one)
    tests = decoders = 0
    for h in product(range(3),repeat=3):
        hist = (1+6*h[0], 6*h[1], 6*h[2])
        s = sum(hist)
        z0 = sum(v*v for v in hist)
        z1 = sum(hist[i]*hist[j] for i,j in ((0,1),(1,2),(2,0)))
        for k in range(1,5):
            marked, unmarked = counts_for_cap(hist,k,rows,group,cyclic,one,pattern)
            assert marked == 15+20*(49**k*s**2-31**k*(z0-z1))
            assert unmarked == 1+20*(49**(2*k)*s**4-31**(2*k)*(z0-z1)**2)//3
            if k == 1:
                assert (marked > 375) == (s > 1)
                assert (unmarked > 9601) == (s > 1)
            if 31**k > s*s:
                modulus = 31**k
                assert (marked-15)//20 * pow(49**k,-1,modulus) % modulus == s*s
                assert (3*(unmarked-1)//20 * pow(49**(2*k),-1,modulus**2)
                        % (modulus**2)) == s**4
                decoders += 1
            tests += 1
    print('900 actual Whitehead link-meridian pairs; 180 nontrivial-axis pattern assignments')
    print(f'{tests} cap/longitude cases using the actual T(2,5) peripheral table; '
          f'{decoders} exact decoder pairs; no-instance counts 375 and 9601')


if __name__ == '__main__':
    main()
