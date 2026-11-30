"""Print signed capacity-one regions and opposite-polarity nomination regions using ternary gates."""

from collections import defaultdict

from ternary_edge_factors_from_signed_sat_clauses import cube_frame


FORK = sum(1 << x for x in range(8) if not x & 1 or x >> 1 == 3)
AND = FORK ^ (1 << 6)
EXACT_ONE = sum(1 << x for x in (1, 2, 4))


class Circuit:
    def __init__(self):
        self.last = 0
        self.tables = {}

    def fresh(self):
        self.last += 1
        return self.last

    def put(self, scope, mask):
        sites = tuple(map(abs, scope))
        if len(set(sites)) != 3 or sites in self.tables:
            raise ArithmeticError("a ternary scope was repeated")
        shift = sum((v < 0) << k for k, v in enumerate(scope))
        self.tables[sites] = cube_frame(mask, shift)

    def tree(self, root, leaves, *, merge=False, exact_root=False):
        if len(leaves) < 2:
            raise ValueError("a binary gate tree needs at least two leaves")
        cut = len(leaves)//2
        children = []
        for part in (leaves[:cut], leaves[cut:]):
            if len(part) == 1:
                children.append(part[0])
            else:
                child = self.fresh()
                self.tree(child, part, merge=merge)
                children.append(child)
        ports = (root, *children)
        if merge:
            ports = tuple(-v for v in ports)
        self.put(ports, AND if exact_root else FORK)


def boundary_ball_chain(size, *, opposed=False, nonlinear=True):
    if size < 5:
        raise ValueError("both children of a nonlinear root must be internal")
    circuit = Circuit()
    roots = [circuit.fresh() for _ in range(size)]
    leaves = [[] for _ in roots]
    for i in range(size):
        for j in range(i+1, size):
            witness = circuit.fresh()
            leaves[i].append(witness)
            leaves[j].append(-witness)
    for root, ports in zip(roots, leaves):
        circuit.tree(root, ports, exact_root=nonlinear)
    left, right = [], []
    for root in roots:
        left.append(circuit.fresh())
        right.append(circuit.fresh())
        circuit.put((left[-1], root, right[-1]), EXACT_ONE)
    chosen = size//2
    for i in range(size-1):
        slot = (right[i], left[i+1], circuit.fresh())
        if i in (chosen-1, chosen):
            # A forced left owner on the earlier slot and right owner on the later require this root.
            pair = 1 if (i == chosen-1) ^ opposed else 2
            allow = (1 << pair) | (1 << (pair+4))
        else:
            allow = sum(1 << x for x in range(8) if x % 4 != 3)
        circuit.put(slot, allow)
    circuit.put((left[0], right[-1], circuit.fresh()), 17)
    return circuit.tables, roots, chosen


def opposite_polarity_regions(formula):
    circuit = Circuit()
    nominations = []
    uses = defaultdict(lambda: ([], []))
    for row in formula:
        if len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row:
            raise ValueError("expected a proper ternary old clause")
        choice = tuple(circuit.fresh() for _ in row)
        circuit.put(choice, EXACT_ONE)
        for lit, port in zip(row, choice):
            uses[abs(lit)][int(lit < 0)].append(port)
        nominations.append(choice)
    for positive, negative in uses.values():
        if not positive or not negative:
            continue
        if len(positive) == len(negative) == 1:
            circuit.put((positive[0], -negative[0], circuit.fresh()), FORK)
            continue
        if len(positive) == 1:
            truth = positive[0]
        elif len(negative) == 1:
            truth = -negative[0]
        else:
            truth = circuit.fresh()
        for group, root in ((positive, truth), (negative, -truth)):
            if len(group) > 1:
                circuit.tree(root, group, merge=True)
    return circuit.tables, nominations


def decode_nominations(formula, nominations, word):
    votes = defaultdict(lambda: [0, 0])
    for row, sites in zip(formula, nominations):
        for lit, v in zip(row, sites):
            votes[abs(lit)][int(lit < 0)] += word[v]
    return {v: int(positive > negative) for v, (positive, negative) in votes.items()}
