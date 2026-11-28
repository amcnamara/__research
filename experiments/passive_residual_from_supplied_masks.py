"""Center-word loss and importance cost after supplying the exact mask marginal."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

from fixed_strength_port_window import new_segment
from interior_selector_marginal import IDENTITY, W, bridge, mul
from one_port_log_odds_sum import add, trace
from passive_clause_packet_controls import printed_rows, truths
from passive_packet_perfect_sample import PacketRing
from two_block_raw_spin_search import private_ports


BITS = (0, 1)


def moment(p, q):
    return sum(x*x/y for x, y in zip(p, q))


def normalize(row):
    total = sum(row)
    return [F(value, total) for value in row]


def doubled_incidence():
    # A proper positive triple fails at zero. Both original homogeneous selector
    # charts are retained, with their exact reward counts on the doubled instance.
    body, _ = private_ports([(1, 2, 3)], 3)
    n_selectors = 36
    lam = F(1, 2**20)
    sites = list(product(BITS, repeat=6))
    local = {}
    for raw, phase in product(sites, BITS):
        gates = [sum(lam**printed_rows(phase, bit, truths(row, raw)).count(0)
                     for bit in BITS) for row in body]
        local[raw, phase] = prod(gates)*(lam**sum(raw) if phase == 0 else 1)
    masses = defaultdict(lambda: [F(0), F(0)])
    for first, second in product(sites, repeat=2):
        mask, center = first[3:], second[:3]
        for phase in BITS:
            rewards = (2 if phase else 1+lam)**n_selectors
            masses[mask, center][phase] += local[first, phase]*local[second, phase]*rewards
    labels = list(product(BITS, repeat=3))
    sector = [sum(sum(masses[x, c]) for c in labels) for x in labels]
    mask_law = normalize(sector)
    target = normalize([sum(sum(masses[x, c]) for x in labels) for c in labels])
    proposal = [F(0)]*len(labels)
    for x, prior in zip(labels, mask_law):
        residual = normalize([masses[x, c][0] for c in labels])
        for i, probability in enumerate(residual):
            proposal[i] += prior*probability
        assert 1-residual[0] < 4*lam
        assert sum(masses[x, c][0] for c in labels) >= lam**sum(x)
    good_p, good_q = 1-target[0], 1-proposal[0]
    assert good_p > F(99, 100) and good_q < 4*lam
    assert moment(target, proposal) >= good_p**2/good_q > 2**17

    by_phase = [[sum(masses[x, c][phase] for x in labels) for c in labels] for phase in BITS]
    passive, active = map(normalize, by_phase)
    active_mass = F(sum(by_phase[1]), sum(sector))
    for cap in (F(1, 256), active_mass, F(1)):
        alpha = min(active_mass, cap)
        clipped = [(1-alpha)*p + alpha*a for p, a in zip(passive, active)]
        tv = sum(abs(p-q) for p, q in zip(target, clipped))/2
        sector_tv = sum(abs(p-a) for p, a in zip(passive, active))/2
        assert tv == (active_mass-alpha)*sector_tv
        if cap == F(1, 256):
            assert tv >= good_p-(1-clipped[0]) > F(3, 4)
        else:
            assert clipped == target
    return len(sites)**2, len(labels)


def open_table(ring, word):
    # Cut one ordinary connector at the first raw pin. Keep the old shifted probe.
    matrix = IDENTITY
    for j in list(range(1, len(ring.blocks)))+[0]:
        block = ring.blocks[j]
        _, opts = ring.local_tables(block.kind, block.control_values(word))
        tab = [[sum(t[a][b] for t in opts) for b in range(3)] for a in range(3)]
        matrix = mul(matrix, tab)
        if j:
            matrix = mul(matrix, bridge(ring.spacer, int(block.kind == "probe")))
    return matrix


def native_splice():
    # A small physical OR fixture with all selector fluctuation states, gates,
    # rewards and ring spins summed. Two raw bits define the mask; the third is read.
    ring = PacketRing.from_clauses(3, [(1, 2, 3)], 1, 1, 1)
    opened = defaultdict(lambda: [[0]*3 for _ in range(3)])
    connector = bridge(1)
    atoms = 0
    for raw in product(BITS, repeat=ring.cut_start):
        word = frozenset(i for i, bit in enumerate(raw) if bit)
        mat = open_table(ring, word)
        assert trace(mul(mat, connector)) == ring.mass(word, summed_cuts=True)
        key = (raw[:2], raw[2], int(2*sum(raw[3:]) > ring.N))
        opened[key] = add(opened[key], mat)
        atoms += 1
    weights = {}
    old_residual = {}
    masks = tuple(product(BITS, repeat=2))
    rho = F(W+2, W-1)
    for x in masks:
        old_residual[x] = normalize([trace(mul(opened[x, c, 0], connector)) for c in BITS])
        for pad in BITS:
            segment = new_segment((x[0], x[1], int(pad == x[0]), int(pad == x[1])), connector)
            inserted = mul(mul(connector, segment), connector)
            for c, phase in product(BITS, repeat=2):
                weights[x, pad, c, phase] = trace(mul(opened[x, c, phase], inserted))
    all_masks = list(product(masks, BITS))
    true_masks = normalize([sum(weights[x, p, c, b] for c, b in product(BITS, repeat=2))
                            for x, p in all_masks])
    target = normalize([sum(weights[x, p, c, b] for x, p in all_masks for b in BITS) for c in BITS])
    proposals = [[F(0), F(0)] for _ in BITS]
    for (x, p), mass in zip(all_masks, true_masks):
        spliced = normalize([weights[x, p, c, 0] for c in BITS])
        for c in BITS:
            assert old_residual[x][c]/rho**3 <= spliced[c] <= old_residual[x][c]*rho**3
            proposals[0][c] += mass*old_residual[x][c]
            proposals[1][c] += mass*spliced[c]
    for q in proposals:
        assert sum(q) == 1 and target != q
        assert moment(target, q) > 1 and moment(target, q) >= target[1]**2/q[1]
    return atoms, 2*len(all_masks)


def constants():
    bracket = F(101, 100)*(1+F(1, 6400))*(1+F(1, 2**48))**2
    assert bracket**32 < 2
    assert F(1, 8)-F(1, 32) == F(3, 32)
    assert F(3*21504, 64*8)-F(28, 32) == 125+F(1, 8)
    assert (1+F(1, 64*1024))**3 < 2


if __name__ == "__main__":
    constants()
    words, masks = doubled_incidence()
    atoms, bounds = native_splice()
    print(f"Verified {words:,} doubled incidence words and {masks} exact supplied mask masses.")
    print(f"Verified {atoms} physical Boolean atoms, {bounds} conditional splice comparisons, "
          "both supplied-mask proposals, three center-marginal clipping checks and the uniform exponent.")
