"""Check regular-matroid branch elimination against literal binary cycle words."""

from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from check_rank_perturbations_across_disjoint_balanced_tables import dimension, spaces, span


def pack(word, positions):
    return sum(((word >> j) & 1) << i for i, j in enumerate(positions))


@cache
def relations(ports, ordinary):
    """All relations with the actual triangle gauge, including zero real outputs."""
    effective = ports - (ports == 3)
    low = (1 << effective) - 1
    result = []
    for space in spaces(effective + ordinary):
        words = {(v & low) | (v >> effective) << ports for v in space}
        if ports == 3:
            words.update([v ^ 7 for v in words])
        result.append(frozenset(words))
    return result


@dataclass
class Arm:
    ports: int
    ordinary: int
    outputs: dict
    deleted: int
    kept: tuple
    section: dict


def reduce_arm(ports, ordinary, relation):
    mask = (1 << ports) - 1
    outputs = {}
    for word in relation:
        outputs.setdefault(word & mask, set()).add(word >> ports)
    allowed = set(outputs)
    free = {trace for trace, ys in outputs.items() if 0 in ys}
    gauge = (7,) if ports == 3 else ()
    free_dim = dimension(free) - len(gauge)
    allowed_dim = dimension(allowed) - len(gauge)
    for basis in permutations(range(ports), ports - len(gauge)):
        units = tuple(1 << j for j in basis)
        if span(gauge + units[:free_dim]) != free:
            continue
        if span(gauge + units[:allowed_dim]) != allowed:
            continue
        kept = basis[free_dim:allowed_dim]
        deleted = mask ^ sum(units[:allowed_dim])
        section = {0: 0}
        for i, j in enumerate(kept):
            y = min(outputs[1 << j])
            section.update({b | 1 << i: v ^ y for b, v in section.items()})
        assert len(kept) <= ordinary - dimension(outputs[0])
        return Arm(ports, ordinary, outputs, deleted, kept, section)
    raise AssertionError("no coordinate basis adapted to the two trace spaces")


def add_block(words, values, offset):
    return {word | value << offset for word in words for value in values}


def check_gluing(center, ordinary, arms, check_unions=False):
    """Compare full images and all distinct minor words with the intrinsic fibers."""
    interfaces = sum(arm.ports for arm in arms)
    literal = set()
    embedded = {}
    for node_word in center:
        received = node_word >> interfaces
        literal_words = {received}
        raw_offset = ordinary
        port_offset = 0
        key = [received]
        canonical = received
        normalized = True
        for arm in arms:
            trace = (node_word >> port_offset) & ((1 << arm.ports) - 1)
            literal_words = add_block(literal_words, arm.outputs.get(trace, ()), raw_offset)
            normalized = normalized and not (trace & arm.deleted)
            kept = pack(trace, arm.kept)
            key.append(kept)
            canonical |= arm.section[kept] << raw_offset
            raw_offset += arm.ordinary
            port_offset += arm.ports
        literal.update(literal_words)
        if normalized:
            key = tuple(key)
            assert key not in embedded or embedded[key] == canonical
            embedded[key] = canonical

    intrinsic = {0}
    raw_offset = ordinary
    for arm in arms:
        intrinsic = add_block(intrinsic, arm.outputs[0], raw_offset)
        raw_offset += arm.ordinary
    expanded = {v ^ y for v in embedded.values() for y in intrinsic}
    assert expanded == literal
    assert len(literal) == len(embedded) * len(intrinsic)
    assert ordinary + sum(len(arm.kept) for arm in arms) <= raw_offset
    bound = max([1] + [arm.ordinary for arm in arms])
    for key, word in embedded.items():
        assert word.bit_count() <= bound * sum(b.bit_count() for b in key)
    if check_unions:
        for left, x in embedded.items():
            for right, y in embedded.items():
                total = tuple(a ^ b for a, b in zip(left, right))
                assert embedded[total] == x ^ y
                union = sum((a | b).bit_count() for a, b in zip(left, right))
                assert (x | y).bit_count() <= bound * union
    return literal


def all_flags():
    comparisons = 0
    flag_counts = set()
    for ports in (0, 1, 3):
        centers = relations(ports, 2)
        for ordinary in range(4):
            for relation in relations(ports, ordinary):
                arm = reduce_arm(ports, ordinary, relation)
                flag_counts.add((ports, sum(0 in ys for ys in arm.outputs.values()),
                                 len(arm.outputs)))
                for center in centers:
                    check_gluing(center, 2, [arm])
                    comparisons += 1
    bad_line = span((3, 15))
    assert bad_line == {0, 3, 12, 15}
    assert not any(1 << j in bad_line for j in range(4))
    return comparisons, len(flag_counts)


def graph_words(edges, dual):
    vertices = sorted({v for e in edges for v in e})
    stars = [sum(1 << i for i, (a, b) in enumerate(edges) if (a == v) != (b == v))
             for v in vertices]
    if dual:
        return frozenset(span(stars))
    return frozenset(word for word in range(1 << len(edges))
                     if all((word & star).bit_count() % 2 == 0 for star in stars))


def named_minor(words, keep, delete):
    deleted = sum(1 << i for i in delete)
    return {pack(word, keep) for word in words if not word & deleted}


def mixed_graphs():
    first = [(0, 1), (1, 2), (0, 2)]
    second = [(0, 3), (3, 4), (0, 4)]
    center_edges = first + second + [e for e in combinations(range(5), 2)
                                     if e not in first + second]
    center = graph_words(center_edges, False)
    # The first star of K3,3 is the gluing triangle of its bond matroid.
    bond_edges = list(product(range(3), range(3, 6)))
    bond = graph_words(bond_edges, True)
    full_arm = reduce_arm(3, 6, bond)
    single = check_gluing(center, 7, [full_arm], check_unions=True)
    # Project the last three branch labels away. The second star reads the old triangle.
    assert named_minor(single, [7, 8, 9] + list(range(7)), []) == center
    # Contract 03 and 14 in the center and retain a triangle on the three branch sets.
    rest = center_edges[3:]
    proxies = [rest.index(e) for e in [(3, 4), (2, 4), (2, 3)]]
    contract = [rest.index(e) for e in [(0, 3), (1, 4)]]
    deleted = set(range(7)) - set(proxies + contract)
    assert named_minor(single, proxies + list(range(7, 13)), deleted) == bond

    both = check_gluing(center, 4, [full_arm, full_arm], check_unions=True)
    fixed_cuts = 0
    for frozen in range(4):
        mask = (7 if frozen & 1 else 0) | (56 if frozen & 2 else 0)
        restricted = check_gluing({w for w in center if not w & mask},
                                  4, [full_arm, full_arm])
        assert restricted <= both
        assert dimension(both) - dimension(restricted) <= mask.bit_count()
        fixed_cuts += 1
    # Pins on the two other attached subtrees can freeze either whole exterior star.
    pinned = []
    for mask in (0, 1, 3, 7, 8, 21, 56, 63):
        relation = frozenset(word for word in bond if not ((word >> 3) & mask))
        pinned.append(reduce_arm(3, 6, relation))
    words = 0
    for left, right in product(pinned, repeat=2):
        physical = check_gluing(center, 4, [left, right], check_unions=True)
        assert physical <= both
        words += len(physical)
    return len(single), len(both), fixed_cuts, words


def tree_groups(parent, weights, budget):
    children = [[] for _ in parent]
    for v, p in enumerate(parent[1:], 1):
        children[p].append(v)
    residual = {}
    finished = []
    for v in reversed(range(len(parent))):
        branches = [residual.pop(w) for w in children[v] if w in residual]
        assert all(sum(weights[u] for u in b) < budget for b in branches)
        nodes = {v}.union(*branches)
        if v == 0 or sum(weights[u] for u in nodes) >= budget:
            finished.append(nodes)
        else:
            residual[v] = nodes
    assert not residual
    assert set.union(*finished) == set(range(len(parent)))
    assert sum(map(len, finished)) == len(parent)
    assert len(finished) - 1 <= sum(weights) // budget
    return len(finished) - 1


def tree_checks():
    rng = Random(271828)
    cases = cuts = 0
    for n in (1, 9, 30, 103):
        shapes = [[-1] + [0] * (n - 1), [-1] + list(range(n - 1)),
                  [-1] + [(i - 1) // 2 for i in range(1, n)]]
        shapes.extend([[-1] + [rng.randrange(i) for i in range(1, n)] for _ in range(7)])
        for parent in shapes:
            for weights in ([0] * n, [1] * n, [9] + [0] * (n - 1),
                            [rng.randrange(5) for _ in range(n)]):
                for budget in (2, 4, 12):
                    cuts += tree_groups(parent, weights, budget)
                    cases += 1
    return cases, cuts


if __name__ == "__main__":
    print("Exhaustive center/branch comparisons and interface dimension flags", all_flags())
    print("One- and two-triangle words, fixed cuts and pinned words", mixed_graphs())
    print("Weighted tree partitions and cut edges", tree_checks())
