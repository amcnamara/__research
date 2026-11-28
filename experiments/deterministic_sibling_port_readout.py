"""Independent local weight, bridge and anchor controls for a deterministic free port."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import prod
from random import Random

from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from passive_clause_packet_controls import printed_rows


BITS = (0, 1)


@lru_cache(None)
def gate_mass(lam, selector, literals):
    return sum(lam**printed_rows(selector, gate, literals).count(0) for gate in BITS)


def gate_inputs(d, center, target, position=0, helper=1, positive=True, remaining=0):
    # All siblings are one. The helper is a distinct occurrence at a distinct old
    # variable; its bit has already been chosen to make its signed literal true.
    triple = [remaining]*3
    triple[position] = target if positive else 1-target
    triple[helper] = 1
    gates = [tuple(triple)]
    for p in [target]+[1]*(d-1):
        gates.extend(((1-center, p, p), (center, 1-p, 1-p)))
    return gates


def compare_laws(lam, old, new, gate_sets, pinned, max_ratio):
    # Maximize each gate ratio separately over its actual allowed selector values.
    # Independence here enumerates all selector assignments, including unequal ones.
    ratios = []
    for i, (before, after) in enumerate(zip(old, new)):
        opts = (pinned,) if i in gate_sets else BITS
        ratios.append(max(gate_mass(lam, s, before)/gate_mass(lam, s, after) for s in opts))
    assert prod(ratios) <= max_ratio


def local_controls():
    tests = 0
    for lam in (F(1, 7), F(1, 2**96)):
        for d in (2, 3, 4, 8):
            for pos, helper in permutations(range(3), 2):
                for positive, remaining in product(BITS, repeat=2):
                    def inputs(z, y):
                        return gate_inputs(d, z, y, pos, helper, positive, remaining)

                    for z in BITS:
                        before, after = inputs(z, 0), inputs(1, 1)
                        failed = {j for j, gate in enumerate(before) if not any(gate)}
                        assert len(failed) == (1 if z else d-1) and all(map(any, after))
                        changed = sum(a != b for a, b in zip(before, after))
                        assert changed == (3 if z else 2*d+1)
                        compare_laws(lam, before, after, failed, 1, 2**changed*lam**len(failed))
                        # Reverse passive flip changes just y. Its separate passive
                        # pin supplies exactly lambda; bound the remaining three gates.
                        compare_laws(lam, inputs(z, 1), inputs(z, 0), {0, 1, 2}, 0, 8)
                        # The helper makes the old clause true at both bit values.
                        # Only one consistency implication can fail, so a single
                        # physical read has error of at least order lambda.
                        for y in BITS:
                            marked = inputs(z, y)[:3]
                            weight = prod(gate_mass(lam, 1, gate) for gate in marked)
                            assert 2*lam <= weight <= (1+lam)**3
                        tests += 2
    # Enumerate explicit nonidentical selector words with a free target in a
    # proper triple. This separately exercises the product-max calculation.
    explicit = 0
    lam = F(1, 11)
    for d, z in product((2, 3), BITS):
        before, after = gate_inputs(d, z, 0), gate_inputs(d, 1, 1)
        failed = {j for j, g in enumerate(before) if not any(g)}
        changed = sum(a != b for a, b in zip(before, after))
        for states in product(BITS, repeat=len(before)):
            if any(states[j] != 1 for j in failed):
                continue
            ratio = prod(gate_mass(lam, s, a)/gate_mass(lam, s, b)
                         for s, a, b in zip(states, before, after))
            assert ratio <= 2**changed*lam**len(failed)
            explicit += 1
    return tests, explicit


def native_weight(z, y, gate_states, pin_states, layout):
    gates = gate_inputs(2, z, y)+[(1, 0, 1)]  # One unchanged donor gate.
    lam = F(15*A+3, 15*A+5)
    truths = (pin_states[0] or not z, pin_states[1] or not y)
    isolated = lam**truths.count(0)*prod(gate_mass(lam, s, g) for s, g in zip(gate_states, gates))
    ordinary = [mul(private(c), bridge(1)) for c in BITS]
    shifted_probe = mul(private(1, probe=True), bridge(1, 1))
    physical = 0
    for aux in product(BITS, repeat=len(gates)):
        bits = list(truths)
        for s, a, g in zip(gate_states, aux, gates):
            bits.extend(printed_rows(s, a, g))
        physical += trace_chain([ordinary[bits[i]] for i in layout]+[shifted_probe])
    return isolated, physical


def shuffled_bridges():
    rng = Random(6123)
    rho = F(W+2, W-1)
    tests = 0
    for z, mode in product(BITS, ("active", "passive")):
        old = (z, 0) if mode == "active" else (z, 1)
        new = (1, 1) if mode == "active" else (z, 0)
        affected = 5*sum(a != b for a, b in zip(gate_inputs(2, *old), gate_inputs(2, *new)))
        affected += sum(a != b for a, b in zip(old, new))
        assert 2*affected == (54 if old == (0, 0) and mode == "active" else 32)
        for _ in range(3):
            layout = list(range(2+30))
            rng.shuffle(layout)
            controls = [rng.randrange(2) for _ in range(6)]
            pins = [rng.randrange(2), int(mode == "active")]
            if mode == "active":
                pins[0] = 1
                for i, g in enumerate(gate_inputs(2, *old)):
                    if not any(g):
                        controls[i] = 1
            else:
                controls[:3] = [0]*3
            i0, p0 = native_weight(*old, controls, pins, layout)
            i1, p1 = native_weight(*new, controls, pins, layout)
            distortion = F(p0, p1)*i1/i0
            assert 1/rho**(2*affected) <= distortion <= rho**(2*affected)
            tests += 1
    return tests


def anchor_edits():
    tests = 0
    for degree in (2, 3, 5):
        owners = (0, 1, 2)+tuple(0 for _ in range(degree-1))
        for signs in product(BITS, repeat=len(owners)):
            def excess(p):
                literals = [b == sign for b, sign in zip(p, signs)]
                failed = int(not any(literals[:3])) + sum(not b for b in literals[3:])
                best = min(sum(p[i] != centers[v] for i, v in enumerate(owners))
                           for centers in product(BITS, repeat=3))
                return sum(p)-failed-best

            size = len(owners)
            prefixes = [tuple(int(i < j) for i in range(size)) for j in range(size+1)]
            if excess(prefixes[0]) >= 0:
                continue
            anchor = next(p for p in prefixes if excess(p) >= 0)
            assert 0 <= excess(anchor) <= 2
            for y, helper in product(BITS, (1, 2)):
                p = list(anchor)
                p[0] = y
                p[helper] = signs[helper]
                for i in range(3, size):
                    p[i] = 1
                assert sum(a != b for a, b in zip(p, anchor)) <= degree+1
                assert -3*(degree+1) <= excess(p) <= 2+3*(degree+1)
                assert p[helper] == signs[helper] and owners[helper] != owners[0]
                tests += 1
    return tests


def earlier_majority_pins():
    # Asymmetric fields on a small coupled selector cycle. Re-evaluate the ordinary
    # conditional at every previously pinned majority subset; no product assumption.
    words = tuple(product(BITS, repeat=6))
    masses = {}
    for x in words:
        cut = sum(a != b for a, b in zip(x, x[1:]+x[:1]))
        field = sum((1+i % 3)*(b != i % 2) for i, b in enumerate(x))
        masses[x] = F(1, 8)**(12*cut+field)
    tests = 0
    for phase in BITS:
        for pins in words:
            sub = {x: mass for x, mass in masses.items()
                   if int(sum(x) > 3) == phase and all(not p or v == phase for p, v in zip(pins, x))}
            for i, pinned in enumerate(pins):
                if not pinned:
                    assert sum(m for x, m in sub.items() if x[i] == phase)*32 >= 31*sum(sub.values())
                    tests += 1
    return tests


def constants():
    good = F(31, 32)
    lam = F(1, 2**96)
    assert 32 <= 2*(5+16)
    # The second split contributes 2^(3d+1)*lambda^(d-1)/good^(d+1),
    # bounded by its degree-two coefficient times lambda for every d>=2.
    assert 8*lam/good < 1 and 20*2+14 <= 42*2 and 20 < 42
    assert 16/good**2 + 128/good**3 < 160
    assert 16/good**4 < 19
    assert F(7, 8)/(1+lam)**3 >= F(1, 2)
    assert 161*lam < 2064*lam < F(1, 1024)


if __name__ == "__main__":
    constants()
    local, explicit = local_controls()
    print(f"Verified {local} gate product bounds, {explicit} explicit selector words, "
          f"{shuffled_bridges()} signed physical bridge ratios and {anchor_edits()} anchor edits.")
    print(f"Verified {earlier_majority_pins()} conditionals after earlier majority pins, and "
          "the degree-uniform active and passive odds coefficients at the original strengths.")
