"""Native unpinned bits on a complete incidence source and its one-port literal switch."""
from fractions import Fraction as F
from itertools import product
from random import Random

from interior_selector_marginal import bridge, mul, private, trace_chain
from passive_clause_packet_controls import printed_rows, truths
from passive_packet_perfect_sample import PacketRing
from two_block_raw_spin_search import loss, private_ports

BITS = (0, 1)


def initially_false_ports(rows):
    """Return zero-based port coordinates before compiler padding."""
    chosen, failed = [], 0
    index = 0
    for row in rows:
        if all(lit > 0 for lit in row):
            failed += 1
            chosen.extend(range(index, index+len(row)))
        index += len(row)
    return failed, chosen


def switched(rows, site):
    """Complement one numbered raw site's occurrences in the ordered source clauses."""
    return [tuple(-lit if abs(lit) == site else lit for lit in row) for row in rows]


def repair_controls():
    words = 0
    for shape in [((1,), (1, 2)), ((1, 2, 3), (2, 1)), ((1, 2), (1, 2), (1, 2))]:
        n = max(max(row) for row in shape)
        for signs in product((-1, 1), repeat=sum(map(len, shape))):
            sig = iter(signs)
            rows = [tuple(v*next(sig) for v in row) for row in shape]
            failed, eligible = initially_false_ports(rows)
            if 8*failed < len(rows):
                continue
            compiled, owners = private_ports(rows, n)
            for word in product(BITS, repeat=n+len(owners)):
                free_ports = word[n:]
                cost = loss(word, compiled)
                ones = sum(free_ports[i] for i in eligible)
                assert ones >= failed-cost
                if 32*cost < len(rows):
                    assert 4*ones >= len(eligible)
                words += 1

    # A positive first-copy loss that is still below the doubled cutoff.
    rows = [tuple(range(i, i+3)) for i in range(1, 385, 3)]
    rows = [row if j < 16 else tuple(-lit for lit in row) for j, row in enumerate(rows)]
    failed, eligible = initially_false_ports(rows)
    compiled, owners = private_ports(rows, 384)
    centers = tuple(int(i % 3 == 0 and i < 39) for i in range(384))
    ports = tuple(centers[i] for i in owners)
    cost = loss(centers+ports, compiled)
    assert cost == 3 < 2*len(compiled)*F(1, 224)/2 and 8*failed == len(rows)
    assert F(sum(ports[i] for i in eligible), len(eligible)) == F(13, 48)
    return words


def native_marginals():
    # One literal occurrence has the smallest nontrivial three printed work roles.
    clauses, owners = private_ports(((1,),), 1)
    site = 2
    rings = [PacketRing.from_clauses(2, r, 1, 1, 1) for r in (clauses, switched(clauses, site))]
    counts = [[ [0, 0] for _ in BITS] for _ in rings]
    comparisons = 0
    for target in BITS:
        for center in BITS:
            for t in product(BITS, repeat=rings[0].N):
                weights = []
                for variant, ring in enumerate(rings):
                    y = target ^ variant
                    raw = (center, y)
                    support = frozenset(i for i, bit in enumerate(raw+t) if bit)
                    mass = ring.mass(support, summed_cuts=True)
                    counts[variant][t[site-1]][y] += mass
                    weights.append(mass)
                if t[site-1]:
                    assert weights[0] == weights[1]
                    comparisons += 1
    assert counts[0][1] == counts[1][1][::-1]
    mean = 0
    active_pin = []
    for by_pin in counts:
        total = sum(map(sum, by_pin))
        mean += F(by_pin[0][1]+by_pin[1][1], 2*total)
        active_pin.append(F(sum(by_pin[1]), total))
    assert min(active_pin)/2 <= mean <= 1-min(active_pin)/2
    assert mean != F(1, 2)
    return comparisons


def shuffled_double():
    # Exercise a non-packet physical order on a doubled incidence instance.
    # The microscopic comparison fixes all gate/reward bits and uses the same
    # shuffled slots and shifted last bridge in the two signed instances.
    old = ((1, -2, 3), (-1, 2))
    one, owners = private_ports(old, 3)
    width = 3+len(owners)
    second = [tuple(v+width if v > 0 else v-width for v in row) for row in one]
    clauses = one+second
    n = 2*width
    compiler = PacketRing.from_clauses(n, clauses, 1, 1, 1)
    N = compiler.N
    eq = [tuple(v-n for v in block.sites) for block in compiler.blocks if block.kind == "equality"]
    rng = Random(275)
    checks = 0
    for base in (0, width):
        for port in range(len(owners)):
            site = base+3+port
            alt = switched(clauses, site+1)
            for selector in BITS:
                for _ in range(4):
                    x = [rng.randrange(2) for _ in range(n)]
                    tau = [rng.randrange(2) for _ in range(N)]
                    tau[site] = selector
                    gates = [rng.randrange(2) for _ in clauses]
                    rewards = [rng.randrange(2) for _ in range(N)]
                    assignments = []
                    for variant in (clauses, alt):
                        body = [int(tau[i] or not bit) for i, bit in enumerate(x)]
                        for j, row in enumerate(variant):
                            body.extend(printed_rows(tau[n+j], gates[j], truths(row, x)))
                        body.extend(int(t or not y) for t, y in zip(tau, rewards))
                        for i, j in eq:
                            body.extend((int(not tau[i] or tau[j]), int(not tau[j] or tau[i])))
                        assignments.append(body)
                        x[site] ^= 1
                    a, b = assignments
                    differences = [i for i in range(len(a)) if a[i] != b[i]]
                    assert differences == ([] if selector else [site])
                    if selector:
                        order = list(range(len(a)))
                        rng.shuffle(order)
                        matrices = [mul(private(bit), bridge(1)) for bit in BITS]
                        probe = mul(private(tau[0], True), bridge(1, 1))
                        assert trace_chain([matrices[a[i]] for i in order]+[probe]) == trace_chain(
                            [matrices[b[i]] for i in order]+[probe])
                    checks += 1
    return checks


if __name__ == "__main__":
    words = repair_controls()
    marginals = native_marginals()
    doubled = shuffled_double()
    print(f"Verified {words} port-word repair bounds and a nonperfect passing example, "
          f"{marginals} literal active-pin mass equalities, and {doubled} microscopic "
          "single-port switches on a doubled source.")
