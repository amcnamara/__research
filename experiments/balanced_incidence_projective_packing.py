"""Decode signed equality/exact-one packets, recognize width-three balance, and lift a cover."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product
import os
import subprocess

from average_and_pointwise_projective_support import signed_padded_layouts
from input_pivots_for_projective_witness_tensors import signed_quotient
from signed_degree_factor_prediction import UnsupportedPackets, signed_degree_list


@dataclass
class Incidence:
    size: int
    rows: tuple
    readout: dict


def signed_incidence(rows, names):
    """Return literal exact-one rows on equality components with every physical bit's readout."""
    mapping, packets = signed_quotient(rows, names, project_ternary=False)
    if packets is None:
        return None
    equalities, exact = defaultdict(list), []
    for scope, forbidden in packets.items():
        flips, degrees = signed_degree_list(scope, forbidden)
        if degrees == (0, len(scope)):
            for v, flip in zip(scope[1:], flips[1:]):
                parity = flips[0] ^ flip
                equalities[scope[0]].append((v, parity))
                equalities[v].append((scope[0], parity))
        elif degrees == (1,):
            exact.append(tuple(zip(scope, flips)))
        else:
            raise UnsupportedPackets("expected signed equality or exact-one")

    components, size = {0: (0, 0)}, 0
    for root, _ in mapping.values():
        if root in components:
            continue
        size += 1
        components[root] = (size, 0)
        pending = [root]
        while pending:
            v = pending.pop()
            for w, parity in equalities[v]:
                expected = (size, components[v][1] ^ parity)
                if w not in components:
                    components[w] = expected
                    pending.append(w)
                elif components[w] != expected:
                    return None

    constraints = []
    for scope in exact:
        row = []
        for v, flip in scope:
            col, offset = components[v]
            row.append(-col if flip ^ offset else col)
        columns = sorted(set(map(abs, row)))
        if len(columns) == len(row):
            constraints.append(tuple(row))
            continue
        # A repeated literal in an exact-one row of width at most three gives a box face.
        valid = [dict(zip(columns, bits)) for bits in product((0, 1), repeat=len(columns))]
        valid = [w for w in valid if sum(w[abs(v)] == int(v > 0) for v in row) == 1]
        if not valid:
            return None
        for col in columns:
            if all(w[col] == valid[0][col] for w in valid):
                constraints.append((col if valid[0][col] else -col,))
    readout = {v: (components[r][0], f ^ components[r][1]) for v, (r, f) in mapping.items()}
    return Incidence(size, tuple(constraints), readout)


def balanced_incidence(rows, size):
    """Test the actual signed matrix with the CMR regular-matroid decomposition algorithm."""
    if not rows:
        return True
    lines = [f"{len(rows)} {size}"]
    for row in rows:
        coefficients = [0] * size
        for lit in row:
            coefficients[abs(lit)-1] = 1 if lit > 0 else -1
        lines.append(" ".join(map(str, coefficients)))
    result = subprocess.run([os.environ.get("CMR_TU", "cmr-tu"), "-", "--algo", "decomposition"],
                            input="\n".join(lines)+"\n", capture_output=True, text=True, check=True)
    answers = {"Matrix IS totally unimodular.": True, "Matrix IS NOT totally unimodular.": False}
    for line in result.stdout.splitlines():
        if line.strip() in answers:
            return answers[line.strip()]
    raise RuntimeError(f"unrecognized CMR verdict: {result.stdout!r} {result.stderr!r}")


def propagate(rows, fixed):
    """Simplify exact-one constraints over the box, updating only forced coordinates."""
    while True:
        changed, remaining = False, []
        for row in rows:
            live = tuple(v for v in row if abs(v) not in fixed)
            chosen = sum(fixed[abs(v)] == int(v > 0) for v in row if abs(v) in fixed)
            if chosen > 1 or (not live and not chosen):
                return None
            if not live:
                continue
            if chosen or len(live) == 1:
                for v in live:
                    fixed[abs(v)] = int((v > 0) != bool(chosen))
                changed = True
            else:
                remaining.append(live)
        if not changed:
            return remaining
        rows = remaining


def box_feasible(rows, pins):
    """Exact on TU input. Integer row corrections decide feasibility of the real box section."""
    fixed = dict(pins)
    rows = propagate(rows, fixed)
    if not rows:
        return rows is not None
    coords = sorted({abs(v) for row in rows for v in row})
    dimension = len(coords)
    bound = max(map(len, rows))
    scale = 2*bound*(dimension+1)
    point = dict.fromkeys(coords, 0)
    # x=point/scale, step=1/scale and permitted row violation=bound/scale.
    for _ in range(4*dimension*bound*(dimension+1)**2+1):
        for row in rows:
            error = sum(point[v] if v > 0 else scale-point[-v] for v in row)-scale
            if abs(error) > bound:
                direction = 1 if error > 0 else -1
                for v in row:
                    delta = direction if v > 0 else -direction
                    point[abs(v)] = max(0, min(scale, point[abs(v)]-delta))
                break
        else:
            return True
    return False


def integral_cover(rows, size):
    """Find a Boolean cover of a TU exact-one system by pinning its integral faces."""
    fixed = {}
    if not box_feasible(rows, fixed):
        return None
    for variable in range(1, size+1):
        if propagate(rows, fixed) is None:
            raise ArithmeticError("an integral face lost feasibility")
        if variable not in fixed:
            fixed[variable] = 0
            if not box_feasible(rows, fixed):
                fixed[variable] = 1
    if not all(sum(fixed[abs(v)] == int(v > 0) for v in row) == 1 for row in rows):
        raise ArithmeticError("invalid cover of a recognized TU system")
    return fixed


def packing_core_word(rows, names):
    rows, names = tuple(rows), tuple(names)
    instance = signed_incidence(rows, names)
    if instance is None:
        return None
    forced = {}
    remaining = propagate(instance.rows, forced)
    if remaining is None:
        return None
    if not balanced_incidence(remaining, instance.size):
        raise UnsupportedPackets("the recovered signed matrix is unbalanced")
    cover = integral_cover(remaining, instance.size)
    if cover is None:
        return None
    cover.update(forced)
    cover[0] = 0
    word = {v: cover[col] ^ flip for v, (col, flip) in instance.readout.items()}
    assert all(any(word[abs(v)] == int(v > 0) for v in row) for row in rows)
    return word


def padded_packing_word(rows, names):
    rows = tuple(rows)
    for order, core, exterior in signed_padded_layouts(rows, names):
        try:
            word = packing_core_word(core, order)
        except UnsupportedPackets:
            continue
        if word is not None:
            word.update(exterior)
            assert all(any(word[abs(v)] == int(v > 0) for v in row) for row in rows)
        return word
    raise UnsupportedPackets("no registered split has a balanced signed incidence matrix")


def predict_packing_bit(rows, names):
    """Use the verified feasibility bit on registered prints, with zero outside the class."""
    try:
        return padded_packing_word(rows, names) is not None
    except ValueError:
        return False
