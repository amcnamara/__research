"""Read every ten-set and trace the final two words through the literal raw printer."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, groupby
from random import Random

from check_all_top_tags_and_neighbor_reports_on_the_hall_face import PAIRS, SQUARE
from check_the_seventeenth_hall_run_on_eleven_per_shore import certified_selector, compile_padded
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from packed_words_on_fixed_half_clique_permissions import packed_native_word


ALL = (1 << 16)-1


def edges(masks, i, j):
    if max(i, j) >= 18:
        return False
    if i > j:
        i, j = j, i
    if i >= 9 or j < 9:
        return True
    j -= 9
    return i//4 > j//4 or (i//4 == j//4 and
                           bool(masks[i//4] & (1 << (4*(i % 4)+j % 4))))


def menu():
    templates = {}
    for word in combinations(range(18), 10):
        pairs = list(combinations(word, 2))
        if not all(edges((ALL, ALL, 1), *p) for p in pairs):
            continue
        occupied = {i//4 for i in word if i < 9}
        tag = min(occupied)
        assert tag == max((i-9)//4 for i in word if i >= 9)
        required = sum(1 << (4*(i % 4)+(j-9) % 4) for i, j in pairs
                       if i < 9 <= j and i//4 == (j-9)//4)
        count = sum((i % 9)//4 == tag for i in word)
        templates[sum(1 << i for i in word)] = (tag, required, count)
    census = Counter((tag, k) for tag, _, k in templates.values())
    assert census == Counter({(t, k): c for t in (0, 1)
                              for k, c in enumerate((56, 140, 80, 10), 5)}) + Counter({(2, 2): 1})
    assert templates[0x3ff00] == (2, 1, 2)
    vertical = Counter()
    for x, y in PAIRS:
        if x in SQUARE and y in SQUARE:
            continue
        arms = [{w for w, (t, need, _) in templates.items()
                 if not need & (x, y, 1-z)[t]} for z in (0, 1)]
        assert arms[0] | {0x3ff00} == arms[1]
        vertical['same'] += len(arms[0])
        vertical['unequal'] += len(arms[0])*(len(arms[0])-1)
        vertical['singleton'] += len(arms[0])
    print('Templates and vertical pairs', len(templates), vertical)
    assert vertical == {'same': 257204, 'unequal': 33829268, 'singleton': 257204}
    return templates


def evaluate(circuit, outputs, masks):
    """Independent on the literal opcode arrays. Bit-pack each gate by input."""
    values = [sum((word >> i & 1) << j for j, word in enumerate(masks)) for i in range(33)]
    full = (1 << len(masks))-1
    inverted = []
    for op, a, b in zip(circuit.ops, circuit.left, circuit.right, strict=True):
        if op in (0, 1):
            values.append(full*op)
        elif op == 2:
            inverted.append(len(values))
            values.append(full ^ values[a])
        elif op == 8:
            values.append(values[a] & values[b])
        else:
            assert op == 14
            values.append(values[a] | values[b])
    assert tuple(inverted) == tuple(circuit.inversions) and len(inverted) == 5
    return [sum((values[w] >> k & 1) << i for i, w in enumerate(outputs))
            for k in range(len(masks))]


def chain(selected, rank):
    """Recompute a maximizing path backwards, independent of the trace order."""
    local = [0]*65536
    child = [None]*65536
    for g in range(1, 65536):
        if selected[g]:
            best = [(local[g ^ (1 << i)] + int(selected[g ^ (1 << i)] != selected[g]),
                     g ^ (1 << i)) for i in range(16) if g >> i & 1]
            local[g], child[g] = max(best)
            assert local[g] <= rank[g]
    assert local[-1] == 9
    path = [ALL]
    while selected[path[-1]]:
        path.append(child[path[-1]])
    return [(g, ALL, 1) for g in path]+[(0, g, 1) for g in path]


def diamonds(templates):
    selected, rank = certified_selector()
    circuit, pos, neg, entries = compile_padded(selected, rank, 1, root=ALL)
    assert (circuit.inputs, entries, len(circuit.ops)) == (33, 47511, 48231)
    path = chain(selected, rank)
    four = [(0, y, z) for y in (823, 311) for z in (0, 1)]
    rng = Random(7831)
    trials = [p for p in PAIRS if not all(x in SQUARE for x in p)]
    cases = path + four + [(ALL ^ x, ALL ^ y, z) for x, y in trials for z in (0, 1)]
    cases.extend((rng.randrange(65536), rng.randrange(65536), rng.randrange(2)) for _ in range(213))
    result = evaluate(circuit, pos+neg, [x | (y << 16) | (z << 32) for x, y, z in cases])
    def options(masks):
        return {w for w, (t, need, _) in templates.items() if not need & ~masks[t]}
    words = []
    for mask, pair in zip(cases, result, strict=True):
        signs, word = divmod(pair, 1 << 18)
        assert signs == ((1 << 18)-1 ^ word if word else 0)
        assert word in options(mask) if word else not options(mask)
        words.append(word)
    assert len([k for k, _ in groupby(words[:len(path)])]) == 19
    actual = words[len(path):len(path)+4]
    assert actual == [0x7f70, 0x7f70, 0, 0x3ff00]
    assert list(map(options, four)) == [{0x7f70}, {0x7f70, 0x3ff00}, set(), {0x3ff00}]
    print('Array, independent inputs and exact last menus', entries, len(cases), actual)
    return four


def literal_failures(rows, bits):
    return [j for j, (x, y, z) in enumerate(rows, 1)
            if bits[abs(x)] == (x < 0) and bits[abs(y)] == (y < 0)
            and bits[abs(z)] == (z < 0)]


def original(four):
    host = PermissionHost(20, 10)
    order = list(combinations(range(20), 2))
    tails = {p: list(host.printed_permissions([edges(p, i, j) for i, j in order])) for p in four}
    total = len(host.clauses) + 8*len(order)
    assert total == 4920896
    for value, edge in ((0x7f70, (6, 14)), (0x3ff00, (8, 17))):
        names = {i for i in range(18) if value >> i & 1}
        actual = host.lift({i+1 for i in names})
        actual.extend([0]*3*len(order))
        assert len(actual) == 1917211
        assert not literal_failures(host.clauses, actual)
        old = four[1]
        packed, rows, score = packed_native_word(
            20, names, {p for p in order if not edges(old, *p)})
        assert (rows, score) == (total, 0)
        assert all(packed[i] == b for i, b in enumerate(actual))
        costs = {}
        for p in four:
            lost = literal_failures(tails[p], actual)
            slots = [i+len(host.clauses) for i in lost]
            assert slots == ([] if edges(p, *edge) else [total-8*(len(order)-1-order.index(edge))])
            costs[p[1:]] = slots
        print('Physical', hex(value), edge, sha256(actual).hexdigest(), total, costs)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    original(diamonds(menu()))
