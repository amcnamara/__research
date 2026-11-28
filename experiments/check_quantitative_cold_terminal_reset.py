"""Audit an explicit good-boundary reset of the 42 raw parities at all cold penalties."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from check_cold_calibration_transient import ALL_CHECKS, GROUPS, INITIAL, direct
from soft_matching_expander_first_edge import TERMINALS


def majority_labels(word):
    return sum((sum(1 - word[v] for v in group) >= 2) << j for j, group in enumerate(GROUPS))


def canonical(labels):
    word = bytearray(INITIAL)
    for j, group in enumerate(GROUPS):
        value = 1 - ((labels >> j) & 1)
        for v in group:
            word[v] = word[v ^ 1] = value
    return word


def terminal_syndrome(word):
    return sum((sum(word[i] for i in row) % 2 == 0) << j for j, row in enumerate(ALL_CHECKS)) + sum(
        (1 - word[i]) << (4 + j) for j, i in enumerate(TERMINALS))


def projection_path(word):
    work = bytearray(word)
    moves = []
    for group in GROUPS:
        for v in group:
            if work[v] != work[v ^ 1]:
                moves.append(v ^ 1)
                work[v ^ 1] ^= 1
        majority = int(sum(work[v] for v in group) >= 2)
        for v in group:
            if work[v] != majority:
                moves.extend((v, v ^ 1))
                work[v] ^= 1
                work[v ^ 1] ^= 1
    assert work == canonical(majority_labels(word)) and len(moves) <= 35
    return moves


def projection_controls():
    rng = Random(14977)
    steps = neutral = 0
    for _ in range(256):
        word = bytearray(rng.randrange(2) for _ in INITIAL)
        labels, start = majority_labels(word), direct(word, 0)
        for i in range(42):
            word[i] ^= 1
            if direct(word, 0) == start:
                assert majority_labels(word) == labels
                neutral += 1
            word[i] ^= 1
        for i in projection_path(word):
            old = direct(word, 0)
            word[i] ^= 1
            assert direct(word, 0) <= old and majority_labels(word) == labels
            steps += 1
        assert word == canonical(labels)
    # This exhausts the variable-side transition table including its matching bit.
    local = 0
    for a, b, c, mate in product((0, 1), repeat=4):
        before = int(len({a, b, c}) > 1) + (a != mate)
        after = int(len({1-a, b, c}) > 1) + (1-a != mate)
        if before == after:
            assert (a + b + c >= 2) == (1-a + b + c >= 2)
        local += 1
    return steps, neutral, local


def six_flip_orders():
    orders = []
    for seq in permutations(range(6)):
        mask, masks = 0, [0]
        for i in seq:
            mask ^= 1 << i
            masks.append(mask)
        orders.append(masks)
    return orders


def coherent_edges():
    orders = six_flip_orders()
    edges = {}
    local_scores = 0
    for labels in range(128):
        start = canonical(labels)
        for j, group in enumerate(GROUPS):
            sites = [*group, *(v ^ 1 for v in group)]
            energies = []
            for mask in range(64):
                work = start.copy()
                for i, v in enumerate(sites):
                    if mask & (1 << i):
                        work[v] ^= 1
                energies.append(direct(work, 0))
                local_scores += 1
            delta = energies[-1] - energies[0]
            assert energies[-1] == direct(canonical(labels ^ (1 << j)), 0)
            up = min(sum(max(0, energies[b] - energies[a]) for a, b in zip(path, path[1:])) for path in orders)
            edges[labels, j] = up, delta
    spectrum = Counter(edges.values())
    assert spectrum == {(1, 0): 384, (2, 2): 192, (0, -2): 192, (1, 1): 48,
                        (0, -1): 48, (3, 3): 16, (0, -3): 16}
    return edges, local_scores, dict(spectrum)


GATEWAYS = {
    2: (17, 16, 12, 13, 14, 15, 25, 24, 37, 36, 41, 40, 38, 39, 27, 26, 28, 29),
    4: (17, 16, 12, 13, 14, 15, 31, 30, 39, 38, 41, 40, 36, 37, 33, 32, 34, 35),
    8: (29, 28, 24, 25, 26, 27, 31, 30, 39, 38, 41, 40, 36, 37, 33, 32, 34, 35),
}


def stage_bounds(edges):
    syndromes = [terminal_syndrome(canonical(i)) for i in range(128)]
    assert sorted(syndromes) == list(range(128))
    energies = list(map(int.bit_count, syndromes))
    assert energies == [direct(canonical(i), 0) for i in range(128)]
    worst = []
    for level in range(1, 8):
        targets = [i for i, value in enumerate(syndromes)
                   if (value in GATEWAYS if level == 1 else energies[i] < level)]
        distance = dict.fromkeys(targets, 0)
        queue = deque(targets)
        while queue:
            x = queue.popleft()
            for j in range(7):
                y = x ^ (1 << j)
                cost, delta = edges[y, j]
                if y not in distance and energies[y] == level and cost <= 1 and delta <= 0:
                    distance[y] = distance[x] + 1
                    queue.append(y)
        worst.append(max(distance[i] for i in range(128) if energies[i] == level))
    assert worst == [1, 3, 3, 2, 1, 1, 1] and 1 + sum(worst) == 13
    gate_steps = 0
    for mark, sequence in GATEWAYS.items():
        word = canonical(syndromes.index(mark))
        energy, uphill = direct(word, 0), 0
        for i in sequence:
            word[i] ^= 1
            new = direct(word, 0)
            uphill += max(0, new - energy)
            energy = new
        assert word == INITIAL and uphill == 2 and len(sequence) == 18
        gate_steps += len(sequence)
    return worst, gate_steps


def first_change_accounting():
    # A three-step trial with a rare first uphill that can fail on its second
    # uphill. The competing downhill is already a successful stage.
    checks = 0
    for departure, eta, trials in product((F(0), F(1, 128), F(1, 8)), (F(1, 256), F(1, 512)), (1, 3, 6)):
        active, down, prescribed = F(1), F(0), F(0)
        witnesses = []
        for t in range(trials):
            up = eta * F(1 + t % 3, 3)
            witnesses.append(active*up*eta/4)
            prescribed += witnesses[-1]
            down += active*departure
            active *= 1 - up - departure
        assert prescribed == sum(witnesses)
        assert prescribed + down >= trials * eta**2/24
        checks += 1
    return checks


def strength_budget():
    L = 2**88
    M = 2*(9*L)**960
    h, D = 42*(1+L), 53
    d = F(1, L*M)
    A = d/(32*D*h**(D+35))
    assert M < L**1921 and d >= F(1, L**1922) and A >= F(1, L**2099)
    assert A**13 / (2*h**35) >= F(1, L**27500)
    assert 1965 + 27500 + 2 - 24*1563 == -8045
    assert 16*2**(-88) == 2**(-84)
    return D, 13, 27500, -8045


if __name__ == '__main__':
    print('Literal majority projection steps and neutral flips:', projection_controls(), flush=True)
    edges, local_scores, spectrum = coherent_edges()
    print('Coherent group flips, six-address orders and literal local scores:',
          len(edges), 720*len(edges), local_scores, spectrum, flush=True)
    print('Maximum same-level routes and exceptional gate flips:', stage_bounds(edges), flush=True)
    print('First-change trials and exact reset constants:', first_change_accounting(), strength_budget(), flush=True)
