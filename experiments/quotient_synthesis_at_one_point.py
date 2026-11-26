"""Enumerate small circuits and compare formal and one-point quotient witnesses."""

from itertools import combinations_with_replacement

from cyclotomic_field_tests import degree_field, power
from cyclic_euler_norms import compile_cyclic
from cyclic_quotient_descent import binpow, divide, field_eval, mul


def program_outputs(budget):
    initial = frozenset([0, 1, 2])
    states = {initial}
    outputs = set(initial)
    for _ in range(budget):
        next_states = set()
        for state in states:
            for left, right in combinations_with_replacement(state, 2):
                for val in [left ^ right, mul(left, right)]:
                    if val not in state:
                        next_states.add(state | {val})
                        outputs.add(val)
        states = next_states
    return outputs


def targets():
    for clauses in [[(1,)], [(1,), (-1,)]]:
        f, length, d, _ = compile_cyclic(1, clauses)
        h = 1 ^ binpow(f, (1 << d) - 1, 1, mul)
        b = 1 | (1 << length)
        q, r = divide(h, b)
        assert (r == 0) == (len(clauses) == 2)
        yield h, b, q if r == 0 else None
    yield 1, 2, None
    yield mul(0b101, 0b1001), 0b101, 0b1001


def check():
    field = degree_field(9)
    outputs = program_outputs(3)
    inverses = [0] + [power(field, i, field.q - 2) for i in range(1, field.q)]
    # Keep the raw circuit candidates, and add the true large quotient when present.
    metrics = []
    for h, b, exact in targets():
        candidates = sorted(outputs | ({exact} if exact is not None else set()))
        if exact is None:
            assert all(h != mul(b, c) for c in candidates)
        detected = off_grid = 0
        for alpha in range(field.q):
            hb = field_eval(field, h, alpha)
            bb = field_eval(field, b, alpha)
            if not bb:
                continue
            off_grid += 1
            scalar = field.mul(hb, inverses[bb])
            hits = [c for c in candidates if field_eval(field, c, alpha) == scalar]
            if exact is not None:
                assert exact in hits
            detected += all(c == exact for c in hits)
        assert detected > 0
        metrics.append((detected, off_grid))
    return len(outputs), metrics


if __name__ == "__main__":
    size, metrics = check()
    print(f"{size} distinct three-gate outputs; separating/off-grid point counts {metrics}")
