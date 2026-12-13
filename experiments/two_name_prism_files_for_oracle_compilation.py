"""Numbered parity controls for compiling an opaque gate into the two-name interface."""

from itertools import product

from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedExactOne, compile_exact_one_prism


def written_gate_cnf(circuit):
    """Translate all listed gates and retain a unique value for each written wire."""
    if circuit.width < 0 or not circuit.nodes:
        raise ValueError("A circuit needs a width and an output")
    variables = circuit.width
    rows = []
    names = []
    for kind, left, right in circuit.nodes:
        if kind == "input" and 0 <= left < circuit.width:
            names.append(left+1)
            continue
        variables += 1
        if kind == "constant" and left in (0, 1):
            rows.append((variables if left else -variables,))
        elif kind in ("and", "xor") and 0 <= min(left, right) and max(left, right) < len(names):
            for a, b in product((0, 1), repeat=2):
                correct = a & b if kind == "and" else a ^ b
                rows.append((-names[left] if a else names[left],
                             -names[right] if b else names[right],
                             variables if correct else -variables))
        else:
            raise ValueError("An explicit list of local Boolean predecessors is required")
        names.append(variables)
    rows.append((names[-1],))
    return variables, tuple(rows)


def parity_prism(width, switches):
    """Program only the signed occurrences of the running XOR, one per step."""
    if width <= 0 or not 0 <= switches < 1 << width:
        raise ValueError("The parity prism needs a nonempty list of Boolean switches")
    rows = [(1, 1, -1)]
    for i in range(width):
        previous = i+1
        if switches >> i & 1:
            previous = -previous
        rows.append((previous, 1, -(i+2)))
    return compile_exact_one_prism(GuardedExactOne(width+1, tuple(rows), width+1))


def programmed_observations(template, switch_positions, switches):
    if not 0 <= switches < 1 << len(switch_positions):
        raise ValueError("Too many programmed positions")
    changed = list(template)
    for j, index in enumerate(switch_positions):
        names, bit = template[index]
        changed[index] = names, bit ^ ((switches >> j) & 1)
    return tuple(changed)
