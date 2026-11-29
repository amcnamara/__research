"""Recognize a four-corner parity print and emit a proof with one live affine equation."""

from dataclasses import dataclass
from conditional_implication_moments import solve_gf2
from degree_four_xor_rectangle_circuits import contradictory_dependency
from named_bit_refutations_with_shared_residual_cubes import Cube


def parity(word, mask):
    return (word & mask).bit_count() & 1


def parse_checks(rows):
    """Recover original clause indices from arbitrarily signed, oriented and reordered triples."""
    by_scope = {}
    for i, row in enumerate(rows):
        sites = tuple(sorted(abs(v)-1 for v in row))
        if len(row) != 3 or sites[0] < 0 or len(set(sites)) != 3:
            raise ValueError("proper ternary rows required")
        forbidden = sum(1 << (-v-1) for v in row if v < 0)
        corners = by_scope.setdefault(sites, {})
        if forbidden in corners:
            raise ValueError("repeated forbidden corner")
        corners[forbidden] = i
    checks = []
    for sites, corners in by_scope.items():
        parities = {bad.bit_count() % 2 for bad in corners}
        if len(corners) != 4 or len(parities) != 1:
            raise ValueError("a scope must contain exactly the four corners of one parity")
        mask = sum(1 << j for j in sites)
        checks.append((sites, mask, 1-parities.pop(), corners))
    return checks


@dataclass
class AffineState:
    equation: tuple
    cube: Cube
    query: int | None = None
    successors: tuple = ()
    failed_row: int | None = None

    def equations(self):
        pins = []
        mask = self.cube.mask
        while mask:
            bit = mask & -mask
            pins.append((bit, int(bool(self.cube.bits & bit))))
            mask ^= bit
        return [self.equation, *pins]


def solve_or_compile(rows):
    checks = parse_checks(rows)
    witness = solve_gf2((mask, rhs) for _, mask, rhs, _ in checks)
    if witness is not None:
        return witness, (), []
    representatives = [rows[next(iter(corners.values()))] for _, _, _, corners in checks]
    dependency = contradictory_dependency(representatives)
    assert dependency
    states = []
    prefix_mask = prefix_bit = 0
    for position in dependency:
        sites, mask, rhs, corners = checks[position]
        first = len(states)
        for depth in range(3):
            for pattern in range(1 << depth):
                pinned = sum(1 << j for j in sites[:depth])
                bits = sum(((pattern >> i) & 1) << j for i, j in enumerate(sites[:depth]))
                states.append(AffineState((prefix_mask, prefix_bit), Cube(pinned, bits), sites[depth]))
        leaves = {}
        for bad, index in corners.items():
            leaves[bad] = len(states)
            states.append(AffineState((0, 0), Cube(mask, bad), failed_row=index))
        next_root = len(states)
        for depth in range(3):
            for pattern in range(1 << depth):
                i = first+(1 << depth)-1+pattern
                state = states[i]
                query_bit = 1 << sites[depth]
                if depth < 2:
                    start = first+(1 << (depth+1))-1+pattern
                    state.successors = (start, start+(1 << depth))
                else:
                    state.successors = tuple(leaves.get(state.cube.bits | (b*query_bit), next_root)
                                             for b in (0, 1))
        prefix_mask ^= mask
        prefix_bit ^= rhs
    assert (prefix_mask, prefix_bit) == (0, 1)
    states.append(AffineState((0, 1), Cube()))
    return None, dependency, states


def verify_proof(rows, states):
    """Check each edge by affine containment, and each ordinary leaf against its original row."""
    assert states and states[0].equations() == [(0, 0)]
    checks = 0
    for i, state in enumerate(states):
        eqs = state.equations()
        if state.query is None:
            if state.failed_row is None:
                assert solve_gf2(eqs) is None
            else:
                for v in rows[state.failed_row]:
                    assert solve_gf2([*eqs, (1 << (abs(v)-1), int(v > 0))]) is None
                    checks += 1
            continue
        assert len(state.successors) == 2
        for b, child in enumerate(state.successors):
            assert i < child < len(states)
            premise = [*eqs, (1 << state.query, b)]
            for mask, val in states[child].equations():
                assert solve_gf2([*premise, (mask, 1-val)]) is None
                checks += 1
    return checks
