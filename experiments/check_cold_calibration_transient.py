"""Find the literal calibration-cell communication heights and test its attractive upper law."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import isqrt

from check_fixed_time_cold_parity import scan

from soft_matching_expander_first_edge import HARD, TERMINALS, positions, printed
from two_positive_rounds_on_expander_copies import from_coordinates, local_coordinates


INITIAL = bytes([1]*42)
ORIGIN = local_coordinates(INITIAL)
ALL_CHECKS = [tuple(printed(j) for j in positions(row)) for row in HARD[-4:]]
GROUPS = [tuple(printed(6*i+j) for j in (0, 2, 4)) for i in range(7)]


def moves():
    columns = []
    for i in range(42):
        word = bytearray(INITIAL)
        word[i] ^= 1
        columns.append(local_coordinates(word) ^ ORIGIN)
    assert len(set(columns)) == 42
    return columns


def loss(f, pin):
    # pin is 0 or 1 for equal neighbors and -1 for a mixed first terminal pair.
    terms = (f >> 18) & 7
    return (((f | (f >> 1)) & 0x1555).bit_count() + ((f >> 14) & 15).bit_count()
            + (f >> 21).bit_count() + (terms >> 1).bit_count()
            + ((terms & 1) != pin if pin >= 0 else 1))


def direct(word, pin):
    terms = [1-word[j] for j in TERMINALS]
    return (sum(a != b for a, b in zip(word[::2], word[1::2]))
            + sum(len({word[i] for i in group}) > 1 for group in GROUPS)
            + sum(sum(word[i] for i in check) % 2 == 0 for check in ALL_CHECKS)
            + sum(terms[1:]) + (terms[0] != pin if pin >= 0 else 1))


def explore(columns, limit, pin):
    if loss(0, pin) > limit:
        return {}, {}
    predecessor, queue = {0: -1}, deque([0])
    witness = {}
    while queue:
        x = queue.popleft()
        if x & ~(7 << 18) == 0:
            witness[x >> 18] = x
        for i, c in enumerate(columns):
            y = x ^ c
            if y not in predecessor and loss(y, pin) <= limit:
                predecessor[y] = i
                queue.append(y)
    return predecessor, witness


def barriers():
    columns = moves()
    rows, total, checked = {}, 0, 0
    # The neutral terminal table always contributes one literal failed observation.
    for pin, caps in ((0, (1, 2, 3, 4)), (-1, (2, 3, 4)), (1, (1, 2, 3, 4))):
        sizes, thresholds, first_read = [], {0: loss(0, pin)}, None
        for cap in caps:
            parent, witnesses = explore(columns, cap, pin)
            sizes.append(len(parent))
            total += len(parent)
            if first_read is None and any(x & (1 << 18) for x in parent):
                first_read = cap
            for pattern, x in witnesses.items():
                thresholds.setdefault(pattern, cap)
                path = []
                while parent[x] != -1:
                    i = parent[x]
                    path.append(i)
                    x ^= columns[i]
                word = bytearray(INITIAL)
                for i in reversed(path):
                    word[i] ^= 1
                    actual = direct(word, pin)
                    assert actual == loss(local_coordinates(word) ^ ORIGIN, pin) <= cap
                    checked += 1
                assert local_coordinates(word) ^ ORIGIN == pattern << 18
        rows[pin] = sizes, tuple(thresholds[j] for j in range(8)), first_read
    assert rows[0] == ([13, 376, 18251, 208475], (0, 3, 3, 3, 3, 3, 3, 4), 2)
    assert rows[-1][1:] == ((1, 4, 4, 3, 4, 3, 4, 4), 2)
    assert rows[1][1:] == ((1, 3, 3, 2, 3, 2, 4, 3), 1)
    return rows, total, checked


def upper_control():
    # Each singleton's incident odd check is joined to its terminal by one label triple.
    paths = []
    for term in TERMINALS:
        group = next(g for g in GROUPS if term ^ 1 in g)
        exits = tuple((i, row) for row in ALL_CHECKS for i in row if i ^ 1 in group)
        assert len(exits) == 1
        exit_site, row = exits[0]
        paths.append(({term, term ^ 1, exit_site ^ 1, exit_site}, group, row))
    assert len(set.union(*(p for p, _, _ in paths))) == 12
    assert len({row for _, _, row in paths}) == 3
    controls = 0
    for slots, group, row in paths:
        term, = slots.intersection(TERMINALS)
        exit_site, = slots.intersection(row)
        identities = sorted(set(row) | set(group) | {term, exit_site})
        for setting in product((0, 1), repeat=len(identities)):
            marks = dict(zip(identities, setting))
            pay = (marks[term]+(marks[term] != marks[term ^ 1])
                   +(len({marks[i] for i in group}) > 1)
                   +(marks[exit_site] != marks[exit_site ^ 1]))
            cost = (0, 1, 0, -1)[sum(marks[i] for i in row)]
            assert cost+pay >= 0
            controls += 1
    # Changing one bit of an even check has cost difference 1,-1,1 as the other count rises.
    # The majorant's cost difference is 1,-1,-1 and can only increase the odds of a one.
    e = (0, 1, 0, -1)
    for lo, hi in product(range(3), repeat=2):
        if lo <= hi:
            assert e[hi+1]-e[hi] <= 1-2*(lo % 2)
    assert 3+4*e[3] == -1
    assert 1563*(20+24*88)-960*(4+88)-10 == 3243986
    assert F(42+12, 1000) < F(1, 10)
    return controls, 42


def rational_norm_interval(w, d):
    """Outward fixed-point bounds for |w|^(1+1/d), for d a power of two."""
    scale = 1 << 100
    x = (w[0]**2+w[1]**2)*scale
    lo, hi = x.numerator//x.denominator, -(-x.numerator//x.denominator)
    def root(bounds):
        a, b = bounds
        return isqrt(a*scale), (isqrt(b*scale-1)+1 if b else 0)
    first = small = root((lo, hi))
    for _ in range(d.bit_length()-1):
        small = root(small)
    return F(first[0]*small[0], scale**2), F(first[1]*small[1], scale**2)


def complex_fibers():
    # A complex coordinate is two rational real entries.
    cases = 0
    values = ((0, 0), (1, 2), (-3, 1), (9, -7), (F(1, 64), F(-1, 128)))
    for weight, h in product((F(1, 16), F(1, 3), F(1, 2), F(7, 8)), (1, 2, 4, 8)):
        d = h*h
        radius = min(weight, 1-weight)/(16*h)
        for a, b in product(values, repeat=2):
            if a == b:
                continue
            m, n = (weight*a[j]+(1-weight)*b[j] for j in (0, 1))
            low = weight*rational_norm_interval(a, d)[0]+(1-weight)*rational_norm_interval(b, d)[0]
            for x, y in ((1, 0), (0, 1), (-1, 0), (F(-3, 5), F(4, 5))):
                def transformed(w):
                    i, j = w[0]-m, w[1]-n
                    return m+radius*(x*i-y*j), n+radius*(y*i+x*j)
                high = (weight*rational_norm_interval(transformed(a), d)[1]
                        +(1-weight)*rational_norm_interval(transformed(b), d)[1])
                assert high <= low
                cases += 1
    return cases


def operator_checks():
    k = 3
    weights = [F(w) for w in (4, 7, 2, 5, 1, 3, 13, 11)]
    state = [F(i == 1) for i in range(1 << k)]
    linear = [F(0)]*len(state)
    checks = 0
    for n in range(1, 13):
        step, slope = scan(state, weights, k), scan(linear, weights, k)
        linear = [v+a-b for v, a, b in zip(slope, state, step)]
        assert linear == [n*(a-b) for a, b in zip(state, step)]
        state = step
        checks += len(state)
    for a, b in product(range(21), repeat=2):
        # p=3/2 on densities a^4,b^4 makes all Dirichlet powers integral.
        assert 8*(a**3-b**3)**2 <= 9*(a**4-b**4)*(a**2-b**2)
        checks += 1
    return checks


if __name__ == '__main__':
    print('Certified complex fiber contractions and operator identities:', complex_fibers(), operator_checks(), flush=True)
    print('Cell sizes and barriers under a zero, mixed, or one terminal halo:', barriers(), flush=True)
    print('Literal disjoint path prices and all-error cell size:', upper_control(), flush=True)
