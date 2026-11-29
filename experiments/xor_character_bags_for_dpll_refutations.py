"""Compile a complete literal DPLL tree into local nonnegative marginal contradictions."""

from collections import Counter
from dataclasses import dataclass


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1) & mask
    yield 0


def failed_event(row):
    """Return (scope, forbidden bits). Source names start at one."""
    if len(row) != 3 or 0 in row or len(set(map(abs, row))) != 3:
        raise ValueError("expected three distinct signed literal sites")
    return (sum(1 << (abs(v)-1) for v in row),
            sum(1 << (-v-1) for v in row if v < 0))


@dataclass(frozen=True)
class DPLLNode:
    unit_rows: tuple
    conflict: int | None = None
    split: int = 0
    children: tuple = ()
    leaves: int = 1


def find_refutation(rows):
    """Return a complete branching refutation or raise ValueError on a satisfying path."""
    events = tuple(map(failed_event, rows))

    def visit(mask, value):
        units = []
        while True:
            scores = Counter()
            for row, (scope, bad) in enumerate(events):
                if (value ^ bad) & scope & mask:
                    continue
                missing = scope & ~mask
                if not missing:
                    return DPLLNode(tuple(units), conflict=row)
                if missing.bit_count() == 1:
                    units.append(row)
                    mask |= missing
                    value |= missing & ~bad
                    break
                while missing:
                    bit = missing & -missing
                    scores[bit] += 1
                    missing ^= bit
            else:
                if not scores:
                    raise ValueError("the search found a satisfying assignment")
                split = max(scores, key=scores.get)
                yes = visit(mask | split, value | split)
                no = visit(mask | split, value)
                return DPLLNode(tuple(units), split=split, children=(no, yes),
                                leaves=no.leaves+yes.leaves)
    return visit(0, 0)


@dataclass(frozen=True)
class ZeroStep:
    """Prove that one marginal atom has mass zero by a cover of local assignments."""
    bag: int
    atom: tuple
    previous: tuple
    source_row: int | None


def compile_refutation(rows, tree):
    """Only decisions into a smaller subtree become coordinates of the current context."""
    events = tuple(map(failed_event, rows))
    steps, branch_bags = [], set()

    def visit(node, fixed, value, known, context, pins):
        # known[v] stores the previously proved zero atom for the opposite value of v.
        for index in (*node.unit_rows, *((node.conflict,) if node.conflict is not None else ())):
            scope, bad = events[index]
            remaining = scope & ~fixed
            if (value ^ bad) & scope & fixed or remaining.bit_count() > 1:
                raise ValueError("incorrect unit or conflicting row in the supplied DPLL tree")
            previous = tuple(known[bit] for bit in known if bit & scope and not bit & context)
            atom = (context | remaining, pins | (remaining & bad))
            steps.append(ZeroStep(context | scope, atom, previous, index))
            if not remaining:
                if index != node.conflict:
                    raise ValueError("unit step has no unassigned bit")
                return
            if index == node.conflict:
                raise ValueError("conflict has one unassigned bit")
            known[remaining] = atom
            fixed |= remaining
            value |= remaining & ~bad
        bit = node.split
        if bit <= 0 or bit & (bit-1) or fixed & bit or len(node.children) != 2:
            raise ValueError("incorrect or repeated split in the supplied DPLL tree")
        if node.leaves != sum(x.leaves for x in node.children):
            raise ValueError("incorrect leaf count")
        light = min(range(2), key=lambda side: node.children[side].leaves)
        branch_bags.add(context | bit)
        light_value, heavy_value = light*bit, (1-light)*bit
        visit(node.children[light], fixed | bit, value | light_value, known.copy(),
              context | bit, pins | light_value)
        known[bit] = (context | bit, pins | light_value)
        visit(node.children[1-light], fixed | bit, value | heavy_value, known,
              context, pins)

    visit(tree, 0, 0, {}, 0, 0)
    return steps, branch_bags


def verify_zero_steps(rows, steps):
    """Check each atom implication from the signed input and earlier zero masses only."""
    events = tuple(map(failed_event, rows))
    zero = set()
    assignments = 0
    for step in steps:
        mask, bits = step.atom
        assert mask & ~step.bag == 0 and bits & ~mask == 0
        assert all(atom in zero for atom in step.previous)
        premises = list(step.previous)
        if step.source_row is not None:
            premises.append(events[step.source_row])
        assert all(s & ~step.bag == 0 and b & ~s == 0 for s, b in premises)
        for free_bits in subsets(step.bag & ~mask):
            local = free_bits | bits
            assert any(local & s == b for s, b in premises)
            assignments += 1
        zero.add(step.atom)
    assert (0, 0) in zero
    return len(zero), assignments
