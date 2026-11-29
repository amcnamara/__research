"""Recover eight joint word states from a single forbidden pair at each bipartite address."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import ceil

from coupling_uniform_words_on_exterior_components import minimum_uniform_atoms
from learning_uniform_lists_from_single_contact_pivots import SingleContactSource
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


ALPHA = Fraction(43, 100)


def corner_table(game):
    if any(q != 4 for q in game.sizes):
        raise ValueError("the two sites of each core component must specify its whole corner")
    table = []
    for line in game.entries:
        if any(x.bit_count() != 1 or y.bit_count() != 1 for x, y in line):
            raise ValueError("each core row must nominate one complete two-bit word")
        table.append(bytes(4*(x.bit_length()-1)+y.bit_length()-1 for x, y in line))
    return tuple(table)


def coincidence_count(table, states):
    return sum(sum((letter >> 2) == w[i] and (letter & 3) == w[len(table)+j]
                   for i, line in enumerate(table) for j, letter in enumerate(line))
               for w in states)


def classify_rows(neighbors):
    """Use common preliminary neighbors to tolerate a small exceptional set per direction."""
    n = len(neighbors)
    representatives = []
    classes = []
    for i, seen in enumerate(neighbors):
        matches = [h for h, r in enumerate(representatives)
                   if 9*(seen & neighbors[r]).bit_count() > n]
        if len(matches) > 1:
            return None
        if matches:
            classes.append(matches[0])
        else:
            if len(representatives) == 7:
                return None
            classes.append(len(representatives))
            representatives.append(i)
    sizes = Counter(classes)
    if len(sizes) != 7 or max(sizes.values())-min(sizes.values()) > 1:
        return None
    return classes


def states_from_classes(table, plant, classes):
    """The missing left classes label both endpoints of every nonplanted right corner."""
    n, m = len(table), len(table[0])
    hit_classes = [[0]*4 for _ in range(m)]
    for c, old, line in zip(classes, plant, table):
        for j, letter in enumerate(line):
            if letter >> 2 == old:
                hit_classes[j][letter & 3] |= 1 << c
    right = []
    matchings = {}
    for seen in hit_classes:
        if seen.count(0) != 1 or any(x.bit_count() != 5 for x in seen if x):
            return None
        edges = [127 ^ x if x else 0 for x in seen]
        occupied = edges[0] | edges[1] | edges[2] | edges[3]
        if occupied.bit_count() != 6:
            return None
        mate = 127 ^ occupied
        edges[seen.index(0)] = 128 | mate
        right.append(edges)
        h = mate.bit_length()-1
        shape = tuple(sorted(edges))
        if h in matchings and matchings[h] != shape:
            return None
        matchings[h] = shape
    if len(matchings) != 7 or len({edge for edges in matchings.values() for edge in edges}) != 28:
        return None
    left = []
    for line, h, old in zip(table, classes, plant):
        shape = matchings[h]
        other = tuple(e for e in shape if not e & 128)
        # The right edge at an address is now known, giving a 4-by-4 assignment price.
        prices = [[0]*4 for _ in range(4)]
        for j, letter in enumerate(line):
            for k, edge in enumerate(shape):
                prices[letter >> 2][k] += (right[j][letter & 3] & edge).bit_count()
        candidates = []
        for perm in permutations(other):
            order = list(perm)
            order.insert(old, 128 | (1 << h))
            score = sum(prices[x][shape.index(e)] for x, e in enumerate(order))
            candidates.append((score, order))
        left.append(min(candidates)[1])
    frames = left + right
    return tuple(tuple(next(x for x, e in enumerate(frame) if e & (1 << u))
                       for frame in frames) for u in range(8))


def oriented_states(table):
    """Use only received corner nominations, trying integer thresholds for the row overlaps."""
    n, m = len(table), len(table[0])
    if min(n, m) < 7:
        return None
    plant = []
    signatures = []
    for line in table:
        counts = Counter(a >> 2 for a in line)
        old = min(range(4), key=lambda x: counts[x])
        plant.append(old)
        signature = 0
        for j, a in enumerate(line):
            if a >> 2 == old:
                signature |= 1 << (4*j+(a & 3))
        signatures.append(signature)
    overlaps = [[(a & b).bit_count() for b in signatures] for a in signatures]
    cuts = {v for i, row in enumerate(overlaps) for v in row[:i]}
    population_cut = 11*ALPHA**2*m/448
    for cut in sorted(cuts, key=lambda x: abs(x-population_cut)):
        neighbors = [sum(1 << j for j, value in enumerate(row) if i != j and value > cut)
                     for i, row in enumerate(overlaps)]
        classes = classify_rows(neighbors)
        if classes is not None:
            states = states_from_classes(table, plant, classes)
            if states is not None:
                yield states


def recover_states(table):
    table = tuple(bytes(row) for row in table)
    if not table or not table[0] or any(len(row) != len(table[0]) or max(row) > 15 for row in table):
        raise ValueError("a nonempty rectangular table of two two-bit nominations is required")
    n, m = len(table), len(table[0])
    seen = set()
    for reverse in (False, True):
        if reverse:
            addresses = [bytes(4*(x & 3)+(x >> 2) for x in col) for col in zip(*table)]
        else:
            addresses = table
        for states in oriented_states(addresses):
            if reverse:
                states = tuple(w[m:]+w[:m] for w in states)
            states = tuple(sorted(states))
            if states not in seen:
                if any(Counter(w[c] for w in states) != dict.fromkeys(range(4), 2)
                       for c in range(n+m)):
                    raise ArithmeticError("the recovered matching failed to give a uniform histogram")
                seen.add(states)
                yield states


def balanced_frames():
    positions = tuple(range(8))
    for first in combinations(positions, 2):
        rest = tuple(p for p in positions if p not in first)
        for second in combinations(rest, 2):
            last = tuple(p for p in rest if p not in second)
            for third in combinations(last, 2):
                yield tuple(0 if p in first else 1 if p in second else 2 if p in third else 3
                            for p in positions)


def sampled_eight_state_list(table, sample):
    """Guess balanced frames on sampled left components, then optimize both shores in order."""
    n, m = len(table), len(table[0])
    counts = Counter(sample)
    if not counts or any(i < 0 or i >= n for i in counts):
        raise ValueError("a nonempty sample of left indices is required")
    anchors = sorted(counts)
    frames = tuple(balanced_frames())
    best = None
    for rest in product(frames, repeat=len(anchors)-1):
        # A common permutation of the eight seed indices fixes the first guessed frame.
        guess = (frames[0],) + rest
        right = []
        for j in range(m):
            price = [[0]*4 for _ in range(8)]
            for i, frame in zip(anchors, guess):
                letter = table[i][j]
                for u, x in enumerate(frame):
                    if x == letter >> 2:
                        price[u][letter & 3] += counts[i]
            right.append(tuple(y for _, y in minimum_uniform_atoms(price)))
        left = []
        score = 0
        for line in table:
            price = [[0]*4 for _ in range(8)]
            for letter, frame in zip(line, right):
                for u, y in enumerate(frame):
                    if y == (letter & 3):
                        price[u][letter >> 2] += 1
            chosen = minimum_uniform_atoms(price)
            score += sum(price[u][x] for u, x in chosen)
            left.append(tuple(x for _, x in chosen))
        if best is None or score < best[0]:
            best = score, tuple(zip(*(left+right)))
            if score == 0:
                break
    return best[1]


def learn_eight_states(table, epsilon, rng):
    epsilon = Fraction(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("accuracy must be in (0,1]")
    n = len(table)
    count = ceil(512*13/epsilon**2)  # 13 exceeds log2(2*2520).
    if n <= count:
        sample = range(n)
    else:
        bits = ceil(64*n/epsilon).bit_length()
        sample = [n*rng.getrandbits(bits) >> bits for _ in range(count)]
    return sampled_eight_state_list(table, sample)


def eight_state_word(printed, rng, epsilon=Fraction(1, 100000)):
    printed = tuple(map(tuple, printed))
    rows, decorated, mapping = recover_printed_junctions(printed)
    source = SingleContactSource(rows)
    table = corner_table(source.game)
    # A certified finite assignment can precede the seven-class reconstruction.
    columns = []
    for _ in source.core:
        keys = [rng.getrandbits(32) for _ in range(8)]
        columns.append([u % 4 for u in sorted(range(8), key=keys.__getitem__)])
    chosen = source.game.refine(zip(*columns), 4)
    if source.mean(chosen) >= Fraction(3, 32):
        for states in recover_states(table):
            if source.game.joint_mass(states) < source.game.joint_mass(chosen):
                chosen = states
            if source.mean(chosen) < Fraction(3, 32):
                break
    if source.mean(chosen) >= Fraction(3, 32):
        candidate = learn_eight_states(table, epsilon, rng)
        if source.game.joint_mass(candidate) < source.game.joint_mass(chosen):
            chosen = candidate
    score, raw = source.complete(chosen)
    return score, _physical_word(printed, rows, decorated, mapping, raw, score), source.mean(chosen)
