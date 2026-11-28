"""Minimum native loss at a supplied body word on pair-shared Fano packets."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from shared_fano_nae_exteriors import fails, recognize, wire_packets


COHERENT_COST = (0, 0, 1, 3, 6)
MIXED_COST = (2, 1, 1, 2, 4)


def packet_profile(packet, body_word):
    changed = sum(body_word[site] != bit for site, bit in zip(packet.ports, packet.profile))
    return (COHERENT_COST if changed in (0, 3) else MIXED_COST), int(changed >= 2)


def exterior_word(packets, body_word):
    import networkx as nx

    graph = nx.Graph()
    incidences = defaultdict(list)
    # Losing one mandatory vertex outweighs the entire range of slot costs.
    bonus = 24 * len(packets) + 1
    for index, packet in enumerate(packets):
        costs, reverse = packet_profile(packet, body_word)
        for site in packet.outside:
            stub = ("stub", index, site)
            default = packet.default[site] ^ reverse
            incidences[site].append((stub, default))
            for j in range(1, 5):
                graph.add_edge(stub, ("slot", index, j), weight=bonus - (costs[j] - costs[j-1]))

    for site, ends in incidences.items():
        if len(ends) == 1:
            graph.add_edge(ends[0][0], ("leaf", site), weight=bonus)
        elif len(ends) == 2:
            (left, a), (right, b) = ends
            if a == b:
                graph.add_edge(left, right, weight=2 * bonus)
            else:
                for stub in (left, right):
                    graph.add_edge(stub, ("middle", site), weight=2 * bonus)
        else:
            raise ValueError("An exterior site must occur in at most two packets")

    partners = {}
    for vertices in nx.connected_components(graph):
        for a, b in nx.max_weight_matching(graph.subgraph(vertices)):
            partners[a], partners[b] = b, a
    word = dict(body_word)
    for site, ends in incidences.items():
        bits = {default ^ (partners[stub][0] == "slot") for stub, default in ends}
        assert len(bits) == 1
        word[site] = bits.pop()
    return word


def complete(rows, body_word):
    """Return the minimum total native loss and a full word at the given pins."""
    packets, _ = recognize(rows)
    exterior = {site for packet in packets for site in packet.outside}
    body = {abs(x) for row in rows for x in row} - exterior
    if set(body_word) != body or any(bit not in (0, 1) for bit in body_word.values()):
        raise ValueError("Supply a Boolean value for every nonexterior site")
    word = exterior_word(packets, body_word)
    return sum(fails(row, word) for row in rows), word


def native_oracle(rows, packets, body_rows, body_word):
    # Exhaust all shared bits; conditional on these, minimize the six literal
    # tests in each packet over its remaining private bits independently.
    counts = Counter(site for packet in packets for site in packet.outside)
    shared = sorted(site for site, count in counts.items() if count == 2)
    by_pair = {frozenset(abs(lit) for lit in row if abs(lit) in counts): row
               for row in rows if any(abs(lit) in counts for lit in row)}
    tables = []
    for packet in packets:
        native = [by_pair[frozenset(pair)] for pair in combinations(packet.outside, 2)]
        local_shared = [site for site in packet.outside if site in shared]
        table = {}
        for bits in product(range(2), repeat=4):
            word = body_word | dict(zip(packet.outside, bits))
            key = tuple(word[site] for site in local_shared)
            loss = sum(fails(row, word) for row in native)
            table[key] = min(table.get(key, 6), loss)
        tables.append(([shared.index(site) for site in local_shared], table))
    return sum(fails(row, body_word) for row in body_rows) + min(
        sum(table[tuple(bits[i] for i in indices)] for indices, table in tables)
        for bits in product(range(2), repeat=len(shared))
    )


def controls():
    checked = mixed = 0
    rng = Random(1400)
    for n in (2, 3, 4):
        for seed in range(2):
            joins = [((a, 4), (b, 4), rng.choice((-1, 1))) for a, b in combinations(range(n), 2)]
            rows = wire_packets(n, joins, seed)
            packets, body_rows = recognize(rows)
            exterior = {site for packet in packets for site in packet.outside}
            body = sorted({abs(lit) for row in rows for lit in row} - exterior)
            for _ in range(4):
                word = {site: rng.randrange(2) for site in body}
                best, filled = complete(rows, word)
                assert best == native_oracle(rows, packets, body_rows, word)
                assert all(filled[site] == bit for site, bit in word.items())
                mixed += sum(len({word[v] ^ b for v, b in zip(p.ports, p.profile)}) == 2
                             for p in packets)
                checked += 1
    print(f"Verified {checked} signed native optima with {mixed} mixed packet occurrences.")


if __name__ == "__main__":
    controls()
