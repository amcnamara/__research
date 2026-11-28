"""Resolve two parity ladders and independently evaluate their shared-mask interpolant."""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Step:
    clause: frozenset
    rule: str
    parents: tuple = ()
    pivot: int = 0


class Proof:
    def __init__(self, shared, left):
        self.shared, self.left = set(shared), set(left)
        self.steps = []

    def add(self, clause, rule, parents=(), pivot=0):
        clause = frozenset(clause)
        assert not any(-lit in clause for lit in clause)
        if rule == "weakening":
            assert self.steps[parents[0]].clause <= clause
        elif rule == "resolution":
            plus, minus = (self.steps[parent].clause for parent in parents)
            assert pivot in plus and -pivot in minus
            assert clause == (plus - {pivot}) | (minus - {-pivot})
        self.steps.append(Step(clause, rule, parents, pivot))
        return len(self.steps) - 1

    def resolve(self, plus, minus, pivot):
        first, second = self.steps[plus].clause, self.steps[minus].clause
        new = (first - {pivot}) | (second - {-pivot})
        if any(-lit in new for lit in new):
            return None
        return self.add(new, "resolution", (plus, minus), pivot)

    def trace(self, root):
        used = {root}
        for node in range(root, -1, -1):
            if node in used:
                used.update(self.steps[node].parents)
        return sorted(used)

    def interpolant(self, mask_bits, nodes):
        labels = {}
        for node in nodes:
            step = self.steps[node]
            if step.rule in ("A", "B"):
                value = step.rule == "B"
            elif step.rule == "weakening":
                value = labels[step.parents[0]]
            else:
                plus, minus = (labels[parent] for parent in step.parents)
                if step.pivot in self.shared:
                    value = minus if mask_bits[step.pivot] else plus
                elif step.pivot in self.left:
                    value = plus or minus
                else:
                    value = plus and minus
            labels[node] = value
        return labels[nodes[-1]]


def gate(proof, old, mask, new, active, side):
    variables = (old, mask, new) if active else (old, new)
    clauses = []
    for bits in product((0, 1), repeat=len(variables)):
        if bits[-1] != (bits[0] ^ (bits[1] if active else 0)):
            clauses.append(proof.add([v if bit == 0 else -v for v, bit in zip(variables, bits)], side))
    return clauses


def eliminate(proof, clauses, variable):
    pos, neg, kept = [], [], {}
    for node in clauses:
        c = proof.steps[node].clause
        if variable in c:
            pos.append(node)
        elif -variable in c:
            neg.append(node)
        else:
            kept[c] = node
    for p in pos:
        for q in neg:
            r = proof.resolve(p, q, variable)
            if r is not None:
                kept[proof.steps[r].clause] = r
    return list(kept.values())


def build_ladders(n, word):
    h = list(range(1, n + 1))
    a = list(range(n + 1, 2 * n + 2))
    b = list(range(2 * n + 2, 3 * n + 3))
    proof = Proof(h, a)
    az = proof.add([-a[0]], "A")
    bz = proof.add([-b[0]], "B")
    equal = [proof.add([-a[0], b[0]], "weakening", (az,)),
             proof.add([a[0], -b[0]], "weakening", (bz,))]
    for i, mask in enumerate(h):
        active = bool(word & (1 << i))
        clauses = equal + gate(proof, a[i], mask, a[i+1], active, "A")
        clauses += gate(proof, b[i], mask, b[i+1], active, "B")
        local_vars = {a[i], b[i], mask, a[i+1], b[i+1]}
        assert all(all(abs(lit) in local_vars for lit in proof.steps[c].clause) for c in clauses)
        for v in (a[i], b[i], mask):
            clauses = eliminate(proof, clauses, v)
        targets = (frozenset((-a[i+1], b[i+1])), frozenset((a[i+1], -b[i+1])))
        equal = [next(c for c in clauses if proof.steps[c].clause == target) for target in targets]
    au, bu = proof.add([a[-1]], "A"), proof.add([-b[-1]], "B")
    intermediate = proof.resolve(au, equal[0], a[-1])
    root = proof.resolve(intermediate, bu, b[-1])
    assert proof.steps[root].clause == frozenset()
    return proof, root


def guarded(proof, nodes, guard):
    other = Proof(proof.shared | {guard}, proof.left)
    indices = {}
    for node in nodes:
        step = proof.steps[node]
        indices[node] = other.add(step.clause | {guard}, step.rule,
                                  tuple(indices[p] for p in step.parents), step.pivot)
    assert other.steps[-1].clause == frozenset([guard])
    return other


def check():
    proofs = mask_tests = face_tests = 0
    width = guarded_width = maximum = 0
    for n in range(1, 7):
        for word in range(1 << n):
            proof, root = build_ladders(n, word)
            nodes = proof.trace(root)
            width = max(width, max(len(proof.steps[k].clause) for k in nodes))
            maximum = max(maximum, len(nodes))
            extra = 3 * n + 3
            restricted = guarded(proof, nodes, extra)
            guarded_width = max(guarded_width, max(len(s.clause) for s in restricted.steps))
            restricted_nodes = list(range(len(restricted.steps)))
            for mask in range(1 << n):
                values = {i + 1: (mask >> i) & 1 for i in range(n)}
                expected = (word & mask).bit_count() % 2
                assert proof.interpolant(values, nodes) == expected
                mask_tests += 1
                values[extra] = 0
                assert restricted.interpolant(values, restricted_nodes) == expected
                face_tests += 1
            proofs += 1
    return proofs, mask_tests, face_tests, width, guarded_width, maximum


if __name__ == "__main__":
    print("Ladder pairs, parity checks, guarded face checks, widths, max DAG nodes:", *check())
