"""Check the terminal minority penalty and its composition with printed Fano diamonds."""

from collections import Counter, defaultdict
from itertools import combinations, count, product
from random import Random

from high_load_fano_ports import PrintedSharing, diamond_rows, input_fails, lift


def occurrence_packets(terminals, fresh):
    """Build one trivalent packet tree per terminal, joined at pairwise sockets."""
    if len(terminals) == 1:
        return []
    sockets = {(i, j): fresh() for i, j in combinations(range(len(terminals)), 2)}
    packets = []
    for i, terminal in enumerate(terminals):
        leaves = [terminal]
        for j in range(len(terminals)):
            if j != i:
                leaves.append(sockets[min(i, j), max(i, j)])
        if len(leaves) == 2:
            leaves.append(fresh())
        while len(leaves) > 3:
            link = fresh()
            packets.append((leaves[0], leaves[1], link))
            leaves = [link] + leaves[2:]
        packets.append(tuple(leaves))
    return packets


def packet_rows(ports, exterior):
    a, b, c, d = exterior
    matchings = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
    return [(port, x, y) for port, pairs in zip(ports, matchings) for x, y in pairs]


def boundary_checks():
    rows = packet_rows((1, 2, 3), (4, 5, 6, 7))
    costs = {}
    for pins in product(range(2), repeat=3):
        costs[pins] = min(sum(input_fails(row, pins + exterior) for row in rows)
                          for exterior in product(range(2), repeat=4))
        assert costs[pins] == int(len(set(pins)) > 1)
    profiles = 0
    for degree in range(1, 5):
        fresh = count(degree + 1).__next__
        packets = occurrence_packets(list(range(1, degree + 1)), fresh)
        free_ports = fresh() - degree - 1
        for pins in product(range(2), repeat=degree):
            best = degree
            for inside in product(range(2), repeat=free_ports):
                word = pins + inside
                loss = sum(costs[tuple(word[v-1] for v in p)] for p in packets)
                best = min(best, loss)
            assert best == min(sum(pins), degree - sum(pins))
            profiles += 1
    return profiles


def split_source(source):
    fresh = count(1).__next__
    terminals = defaultdict(list)
    work = []
    for row in source:
        new_row = []
        for lit in row:
            site = fresh()
            terminals[abs(lit)].append(site)
            new_row.append(site if lit > 0 else -site)
        work.append(tuple(new_row))
    packets = []
    for sites in terminals.values():
        for ports in occurrence_packets(sites, fresh):
            packets.extend(packet_rows(ports, [fresh() for _ in range(4)]))
    return fresh() - 1, terminals, work + packets


def check_layout(source):
    sites, terminals, rows = split_source(source)
    pairs = Counter(pair for row in rows for pair in combinations(sorted(map(abs, row)), 2))
    degrees = Counter(abs(v) for row in rows for v in row)
    assert max(pairs.values()) == 1 and max(degrees.values()) <= 4
    expected = 0
    for copies in terminals.values():
        degree = len(copies)
        if degree <= 2:
            expected += (1, 13)[degree - 1]
        else:
            expected += degree * (11 * degree - 21) // 2
    assert sites == expected <= 18 * max(map(len, terminals.values())) * len(source)
    return sites, terminals, rows


def composed_checks():
    # Test a signed word with a conflicting occurrence copy through the entire printed chain.
    source = [(1, 2, 3), (-1, 4, 5)]
    sites, terminals, rows = check_layout(source)
    compiled = PrintedSharing(diamond_rows(sites, rows))
    assert len(compiled.rows) == sites * 456
    rng = Random(1300)
    for _ in range(20):
        bits = tuple(rng.randrange(2) for _ in range(sites))
        old = tuple(int(2*sum(bits[s-1] for s in terminals[v]) > len(terminals[v]))
                    for v in range(1, 6))
        split_loss = sum(input_fails(row, bits) for row in rows)
        assert sum(input_fails(row, old) for row in source) <= split_loss
        assert lift(compiled, bits)[1] == split_loss
    for degree in (3, 4, 5, 8):
        check_layout([(1, 2*j+2, -(2*j+3)) for j in range(degree)])
    return 20 * len(compiled.rows)


def padding_check():
    fano = [tuple(1+(i+j)%7 for j in (0, 1, 3)) for i in range(7)]
    best, witness = min((sum(input_fails(row, bits) for row in fano), bits)
                        for bits in product(range(2), repeat=7))
    assert best == 1
    for padding in (0, 2):
        clauses = fano + [(8+3*j, 9+3*j, 10+3*j) for j in range(padding)]
        model = PrintedSharing(diamond_rows(7+3*padding, clauses))
        assert lift(model, witness + (0, 0, 1)*padding)[1] == 1
        assert len(model.rows) == 456*(7+3*padding)


if __name__ == "__main__":
    print(f"{boundary_checks()} terminal profiles minimized over every internal port assignment.")
    print(f"{composed_checks():,} printed diamond rows scored on signed split-word lifts.")
    padding_check()
    print("Padding preserved one failure on connected chains with 3,192 and 5,928 native rows.")
