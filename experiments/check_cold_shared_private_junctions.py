"""Literal opposite-promise clauses with shared private variables and four-way branching."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_counted_boundaries_on_a_private_clause_cycle import forbidden
from check_planar_cold_clause_partition import pair_rows
from check_short_trace_contexts import literal_packet
from cold_shared_private_junctions import junction_estimate
from counted_boundaries_on_a_private_clause_cycle import CyclePacket


def source(private_edges, kinds):
    """Print one distinct retained cycle edge per marked link; pads are all fresh."""
    k = len(kinds)
    assert k == len(private_edges) and k >= 3
    marks = [(i+1, (i+1) % k+1) for i in range(k)]
    core = tuple(row for i, (u, v) in enumerate(marks)
                 for row in pair_rows(u, v, (1, 0), k+i+1))
    state_count = 1 + max(v for edge in private_edges for v in edge)
    packets = []
    for i, ((u, v), edge, kind) in enumerate(zip(marks, private_edges, kinds)):
        left, right = (2*k+1+j for j in edge)
        helper = 2*k+1+state_count+i
        width, a = kind
        if width == 13:
            rows = [forbidden((u, v, h), (x, y, 1-wanted))
                    for h, wanted in ((left, a), (right, 1-a))
                    for x, y in product((0, 1), repeat=2)
                    for _ in range(1+(x ^ y))]
            rows.append((left, right, helper))
        else:
            assert width == 5
            raw = literal_packet(left, right, helper, "A", (u, v))
            # The original head literals request one; switch the actual endpoint names.
            flip = {left if a == 0 else right}
            if i % 2:
                flip.add(helper)
            rows = [tuple(-lit if abs(lit) in flip else lit for lit in row)
                    for row in raw.rows]
        packets.append(CyclePacket((u, v), left, right, (helper,), tuple(rows)))
    assert all(len({abs(lit) for lit in row}) == 3
               for row in (*core, *(r for p in packets for r in p.rows)))
    return core, tuple(packets)


def clause_masks(rows, names):
    index = {v: 1 << i for i, v in enumerate(names)}
    return [(sum(index[abs(lit)] for lit in row),
             sum(index[-lit] for lit in row if lit < 0)) for row in rows]


def histogram_weight(counts):
    # Evaluate the exact generating function at 2^-256 via integer shifts.
    top = max(counts)
    return Fraction(sum(n << (256*(top-loss)) for loss, n in counts.items()), 1 << (256*top))


def enclosed(actual, center, bits):
    ratio = max(actual/center, center/actual)
    assert bits >= 0
    # Use the stronger floor bound where it already succeeds. The remaining
    # small denominators can be tested exactly without floating point logs.
    if ratio <= 2**int(bits):
        return True
    bits = Fraction(bits)
    return ratio**bits.denominator <= 2**bits.numerator


def private_score(cert, packets, core_word):
    value = cert.constant_bits
    for p in packets:
        u, v = p.edge
        difference = ((core_word >> (u-1)) ^ (core_word >> (v-1))) & 1
        value += cert.edge_bits.get(tuple(sorted(p.edge)), 0)*difference
    return Fraction(2)**value


def literal_small(core, packets):
    # No transfer tables or factorized clause sums are used here.
    k = len(packets)
    packet_rows = tuple(r for p in packets for r in p.rows)
    all_rows = (*core, *packet_rows)
    names = sorted({abs(lit) for row in all_rows for lit in row})
    private = sorted({abs(lit) for row in packet_rows for lit in row} - set(range(1, k+1)))
    named_states = sorted({h for p in packets for h in (p.left, p.right)})
    native = clause_masks(all_rows, names)
    local = clause_masks(packet_rows, [*range(1, k+1), *private])
    hist = Counter(sum((word & scope) == bad for scope, bad in native)
                   for word in range(1 << len(names)))
    cert = junction_estimate(core, packets)
    assert enclosed(histogram_weight(hist), cert.center, cert.error_bits)
    argmins = {}
    for x in range(1 << k):
        conditional = Counter()
        state_min = {}
        for h in range(1 << len(private)):
            word = x | (h << k)
            loss = sum((word & scope) == bad for scope, bad in local)
            conditional[loss] += 1
            state = tuple((h >> private.index(v)) & 1 for v in named_states)
            state_min[state] = min(state_min.get(state, loss), loss)
        assert enclosed(histogram_weight(conditional), private_score(cert, packets, x),
                        cert.error_bits)
        argmins[x] = {state for state, f in state_min.items() if f == min(state_min.values())}
    assert cert.error_bits <= 6*len(all_rows)
    return min(hist), 1 << len(names), argmins, cert


def parallel_promises():
    results = []
    scopes = []
    for selectors in ((0, 0, 0, 0), (0, 0, 1, 1)):
        core, packets = source([(0, 1)]*4, [(13, bit) for bit in selectors])
        loss, count, argmins, cert = literal_small(core, packets)
        rows = (*core, *(r for p in packets for r in p.rows))
        scopes.append(tuple(tuple(map(abs, row)) for row in rows))
        assert len(rows) == 60 and loss == (4 if any(selectors) else 0)
        assert not loss or 16*loss > len(rows)
        assert cert.error_bits < 6*len(rows)
        threshold = Fraction(2)**(-6*len(rows))
        assert (cert.center > threshold) == (loss == 0)
        assert cert.cold_decision() == (loss == 0)
        results.append((len(rows), loss, count, cert.error_bits))
    assert scopes[0] == scopes[1]
    return results


def switching_private_optimum():
    core, packets = source([(0, 1)]*3, [(13, 0), (5, 1), (5, 1)])
    bare = junction_estimate(core, packets)
    bare_rows = len(core) + sum(len(p.rows) for p in packets)
    assert bare.error_bits > 6*bare_rows
    # Doubling one directed retained penalty adds two real clauses. The
    # same conditional switch now lies inside the named decision budget.
    core = core + core[:2]
    loss, count, argmins, cert = literal_small(core, packets)
    assert cert.cold_decision()
    # The bit on vertex 3 disagrees on both five-row links and on no 13-row link.
    assert loss == 0 and argmins[0] == {(0, 1)} and argmins[4] == {(1, 0)}
    return count, len(argmins), bare_rows, bare_rows+2, cert.error_bits


def nonplanar_private():
    # K3,3 on private states; only the retained cycle is planar. Sum native
    # one-bit helpers exactly after fixing the six private endpoint values.
    edges = list(product(range(3), range(3, 6)))
    core, packets = source(edges, [(13, (u+v) & 1) for u, v in edges])
    cert = junction_estimate(core, packets)
    assert cert.error_bits < 6*(len(core)+13*len(edges))
    states = sorted({h for p in packets for h in (p.left, p.right)})
    sites = {h: j for j, h in enumerate(states)}
    comparisons = 0
    thermal = Fraction(1, 1 << 256)
    for x in (0, 1, 0b101010101, 0b111000111):
        total = Fraction(0)
        for h in range(1 << len(states)):
            coefficient = Fraction(1)
            for p in packets:
                u, v = p.edge
                names = (u, v, p.left, p.right, *p.helpers)
                values = ((x >> (u-1)) & 1, (x >> (v-1)) & 1,
                          (h >> sites[p.left]) & 1, (h >> sites[p.right]) & 1)
                subtotal = Fraction(0)
                for z in (0, 1):
                    word = dict(zip(names, (*values, z)))
                    loss = sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in p.rows)
                    subtotal += thermal**loss
                coefficient *= subtotal
                comparisons += 2
            total += coefficient
        assert enclosed(total, private_score(cert, packets, x), cert.error_bits)
    return len(states), len(edges), comparisons, cert.error_bits


def growing_regular_promises():
    results = []
    for k in (4, 7, 16):
        arcs = [(u, k+(u+j) % k) for u in range(k) for j in range(4)]
        assert all(d == 4 for d in Counter(v for e in arcs for v in e).values())
        scopes = []
        for far in (False, True):
            kinds = [(13, int(far and j >= 2)) for _ in range(k) for j in range(4)]
            core, packets = source(arcs, kinds)
            rows = (*core, *(r for packet in packets for r in packet.rows))
            scopes.append(tuple(tuple(map(abs, r)) for r in rows))
            word = dict.fromkeys({abs(lit) for row in rows for lit in row}, 0)
            requests = {}
            for packet, (_, a) in zip(packets, kinds):
                word[packet.right] = word[packet.helpers[0]] = 1
                for state, bit in ((packet.left, a), (packet.right, 1-a)):
                    requests.setdefault(state, Counter())[bit] += 1
            # Each wrong requested endpoint costs at least one. The following
            # literal word attains the sum of the separate site lower bounds.
            floor = sum(min(counts[0], counts[1]) for counts in requests.values())
            actual = sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in rows)
            assert actual == floor == (4*k if far else 0)
            assert len(rows) == 60*k and (not far or 16*floor > len(rows))
            cert = junction_estimate(core, packets)
            assert cert.error_bits == ((256*k if far else 0) + 3*k)
            assert cert.cold_decision() != far
            results.append((k, len(rows), floor, cert.error_bits))
        assert scopes[0] == scopes[1]
    return results


if __name__ == "__main__":
    print("Equal-scope YES and far NO (clauses, minimum, literal words, error bits)", parallel_promises())
    print("Mixed five/thirteen-row private optimum switches", switching_private_optimum())
    print("Nonplanar private graph (sites, packets, literal fillings, error bits)", nonplanar_private())
    print("Four-regular private networks (shore, clauses, minimum, error bits)", growing_regular_promises())
