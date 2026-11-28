"""Literal true buffers, a marked XOR tail, and four-copy probability ranks."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from interior_selector_marginal import A, W, IDENTITY, bridge, mul, power, private, trace_chain
from permuted_cycle_body_edges import even_block


BITS = (0, 1)
ROWS = tuple(product(BITS, repeat=2))


def gate_controls(parent, output, row, gate):
    first = int(output != (1 ^ row[0] ^ row[1]))
    observed = (1, 1-first, gate)
    guard = [int(observed != (u, v, 1-u*v)) for u, v in ROWS]
    return (*guard, int(not gate or parent != row))


def packet_sums(parent, output, penalty, marker):
    weight = 1
    for row in ROWS:
        z = 0
        for gate in BITS:
            controls = gate_controls(parent, output, row, gate)
            z += penalty**controls.count(0) * (marker if row == (0, 0) and not controls[-1] else 1)
        weight *= z
    return weight


def check_rates():
    checks = 0
    for penalty, marker in product((F(1, 16), F(2, 11), F(1, 128)), (F(9, 8), F(3, 2), F(1))):
        for parent in ROWS:
            pair = [packet_sums(parent, w, penalty, marker) for w in BITS]
            k = marker if parent == (0, 0) else 1
            p = penalty*(1+k)/((1+penalty)*(1+penalty*k))
            assert sum(pair) == (1+penalty)**4*(1+penalty*k)
            assert pair[1 ^ parent[0] ^ parent[1]] == sum(pair)*p
            checks += 2
    return checks


def marker_bounds(spacer):
    s = F(1, W**spacer)
    c = W-s
    matrices = [mul(private(i), bridge(spacer)) for i in BITS]
    false, true = [tuple(tuple(s*x for x in row) for row in even_block(m)) for m in matrices]
    assert false == ((3*(A+1), 6*(A+1)), (6*A, 12*A))
    assert true == ((c+3*s, 2*c), (2*c, 4*c+6*s))
    (a, b), (_, d) = true
    lo, hi = F(2), F(3)
    for _ in range(230):
        mid = (lo+hi)/2
        if b*mid**2+(a-d)*mid-b <= 0:
            lo = mid
        else:
            hi = mid
    def num(r):
        return ((A+1)*r-2*A)*(r-2)
    def den(r):
        return (A+1+2*A*r)*(1+2*r)
    lower, upper = num(lo)/den(hi)/s, num(hi)/den(lo)/s
    assert F(1, 5000000) < lower < upper < F(1, 3000000)
    return lower, upper


def det(m):
    return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))


def pair_count(p, q):
    return ((1-p)*(1-q), p*(1-q)+q*(1-p), p*q)


def prefix_grams(copies):
    t, mark = F(1, 8), F(7, 5)
    packet = {(parent, w): packet_sums(parent, w, t, mark) for parent in ROWS for w in BITS}
    paths = tuple(product(BITS, repeat=4))
    totals = {row: packet[row, 0]+packet[row, 1] for row in ROWS}
    probs = [packet[row, 1]/totals[row] for row in ((1, 1), (0, 0), (0, 1))]
    checks = 0
    smallest = None
    # Prefixes with equal within-block counts have the same likelihood here.
    for length in range(3):
        for counts in product(range(copies+1), repeat=length):
            joint = [F(0)]*3
            for path in paths:
                rows = tuple(zip(path, path[1:]))
                weight = prod(packet[row, 1]**i*packet[row, 0]**(copies-i) for row, i in zip(rows, counts))
                weight *= prod(totals[row]**copies for row in rows[length:])
                here = rows[length]
                group = 2 if here[0] != here[1] else 1-here[0]
                joint[group] += weight
            posterior = [v/sum(joint) for v in joint]
            columns = [pair_count(p, p) for p in probs]
            gram = [[sum(w*u[i]*u[j] for w, u in zip(posterior, columns)) for j in range(3)] for i in range(3)]
            value = det(gram)
            expected = 4*prod(posterior)*prod((probs[j]-probs[i])**2 for i, j in combinations(range(3), 2))
            assert value == expected and value > 0
            smallest = value if smallest is None else min(smallest, value)
            # A position-specific two-product policy at this same prefix.
            a = F(1+sum(counts)%7, 10)
            pairs = [(pair_count(a, 1-a), pair_count(F(2, 5), a)),
                     (pair_count(F(3, 7), F(1, 5)), pair_count(a, F(4, 9)))]
            compare = [[sum(w*l[i]*r[j] for w, (l, r) in zip((a, 1-a), pairs))
                        for j in range(3)] for i in range(3)]
            assert det(compare) == 0
            assert sum(abs(gram[i][j]-compare[i][j]) for i, j in product(range(3), repeat=2)) >= value
            checks += 1
    return checks, smallest


def literal_ring(spacer, buffer):
    # Two genuine physical repetitions per gate clause, active selectors,
    # four copies, and one true probe followed by the exceptional connector.
    letters = [mul(private(c), bridge(spacer)) for c in BITS]
    pad = power(letters[1], buffer)
    unit = {(c, d): mul(power(letters[c], d), pad) for c in BITS for d in (1, 2)}
    probe = mul(private(1, probe=True), bridge(spacer, demand=1))
    table = [[0]*3 for _ in range(3)]
    for parent in ROWS:
        packets = []
        for output in BITS:
            mat = IDENTITY
            for row in ROWS:
                options = []
                for gate in BITS:
                    local = IDENTITY
                    for j, c in enumerate(gate_controls(parent, output, row, gate)):
                        groups = (2,) if row == (0, 0) and j == 4 else (1, 1)
                        for size in groups:
                            local = mul(local, unit[c, size])
                    options.append(local)
                summed = [[options[0][i][j]+options[1][i][j] for j in range(3)] for i in range(3)]
                mat = mul(mat, summed)
            packets.append(mat)
        for word in product(BITS, repeat=4):
            weight = trace_chain([packets[w] for w in word]+[probe])
            table[sum(word[:2])][sum(word[2:])] += weight
    assert det(table) > 0
    return F(det(table), sum(map(sum, table))**3)


if __name__ == "__main__":
    print(f"Checked {check_rates()} integrated four-gate packet values.")
    for k in (1, 2, 4, 8):
        low, high = marker_bounds(k)
        print(f"Spacer {k}: marker excess divided by 1024^-K is {float((low+high)/2):.11g} "
              f"in a rational interval of width {float(high-low):.2g}.")
    for n in (4, 24):
        count, small = prefix_grams(n)
        print(f"Checked {count} conditional three-rate and two-product tables at {n} copies; minimum determinant {float(small):.4g}.")
    for k, length in ((1, 1), (1, 2), (2, 1)):
        value = literal_ring(k, length)
        print(f"Literal clamped four-copy ring at K={k}, buffer={length}: determinant {float(value):.5g}.")
