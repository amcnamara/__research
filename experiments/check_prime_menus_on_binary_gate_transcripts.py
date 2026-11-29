"""Independent Boolean truth-table checks of degree certification on every named wire."""

from collections import Counter
from math import gcd, prod

from prime_characteristics_of_named_boolean_gates import audit_gate_menu


def signed_sum(mask, sites):
    return sum((-1)**(sites - x.bit_count()) for x in range(1 << sites) if mask >> x & 1)


def binary_joint_patterns():
    counts = Counter()
    for d in (1, 2):
        n = d + 1
        cube = (1 << (1 << n)) - 1
        balanced = [f for f in range(cube + 1) if signed_sum(f, n) == 0]
        deltas = [signed_sum(f, n) for f in range(cube + 1)]
        joint_patterns = set()
        output_values = [set() for _ in range(16)]
        for left in balanced:
            for right in balanced:
                # Pattern index = left + 2*right.
                fibers = (~left & ~right & cube, left & ~right, ~left & right, left & right)
                joint_patterns.add(tuple(deltas[mask] for mask in fibers))
                for gate in range(16):
                    result = sum(mask for i, mask in enumerate(fibers) if gate >> i & 1)
                    output_values[gate].add(deltas[result])
        limit = 1 << (d - 1)
        expected = range(-limit, limit + 1)
        assert joint_patterns == {(t, -t, -t, t) for t in expected}
        for gate in range(16):
            assert output_values[gate] == {signed_sum(gate, 2) * t for t in expected}
        counts["ordered balanced parents and binary gates"] += 16 * len(balanced)**2
    return counts


class Circuit:
    def __init__(self, sites):
        self.sites = sites
        self.gates = []

    def gate(self, table, *parents):
        self.gates.append((parents, table))
        return self.sites + len(self.gates) - 1

    def less(self, address, limit):
        """Compare a little-endian address with a hardcoded integer in linear size."""
        if limit == 1 << len(address):
            return self.gate(3, 0)
        less = self.gate(0, 0)
        for i, parent in enumerate(address):
            negated = self.gate(1, parent)
            less = self.gate(14 if limit >> i & 1 else 8, negated, less)
        return less

    def parity(self, address):
        # De Morgan gates here keep XOR confined to the declared final primitive.
        odd = address[0]
        for parent in address[1:]:
            both = self.gate(8, odd, parent)
            either = self.gate(14, odd, parent)
            odd = self.gate(8, either, self.gate(1, both))
        return odd


def address_circuit(d, mass, final):
    circuit = Circuit(d + 1)
    address = list(range(d))
    parity = circuit.parity(address)
    if final in ("mux", "decomposed mux"):
        allowed = circuit.less(address, mass)
        low = circuit.gate(8, allowed, parity)
        high = circuit.gate(8, allowed, circuit.gate(1, parity))
        if final == "mux":
            circuit.gate(0b11100100, d, low, high)
        else:
            left = circuit.gate(8, circuit.gate(1, d), low)
            right = circuit.gate(8, d, high)
            circuit.gate(14, left, right)
    else:
        allowed = circuit.less(address[:-1], mass)
        selected = parity if d % 2 else circuit.gate(1, parity)
        marked = circuit.gate(8, selected, allowed)
        circuit.gate(6 if final == "xor" else 8, marked, d)
    assert len(circuit.gates) <= 6 * d + 8
    return circuit


def integer_images(circuit):
    n = circuit.sites
    tables = [[] for _ in range(n + len(circuit.gates))]
    for word in range(1 << n):
        values = [word >> i & 1 for i in range(n)]
        for parents, gate in circuit.gates:
            index = sum(values[parent] << j for j, parent in enumerate(parents))
            values.append(gate >> index & 1)
        for table, value in zip(tables, values):
            table.append(value)

    def coefficient(table, mask):
        term = mask
        total = 0
        while True:
            total += (-1)**((mask ^ term).bit_count()) * table[term]
            if not term:
                return total
            term = (term - 1) & mask

    return [{m: c for m in range(1 << n) if (c := coefficient(t, m))} for t in tables]


def checked_audit(circuit, d, primes, universal, counts):
    images = integer_images(circuit)
    bad_names = [i for i, image in enumerate(images)
                 if any(mask.bit_count() > d and any(c % p for p in primes)
                        for mask, c in image.items())]
    modulo_obstruction = bool(bad_names)
    actual = audit_gate_menu(circuit.sites, circuit.gates, d, primes)
    assert actual.universal == universal, (d, primes, universal, actual)
    assert (actual.obstruction is not None) == modulo_obstruction
    if actual.obstruction is not None:
        witness = actual.obstruction
        assert witness.gate == bad_names[0] and witness.prime in primes
        assert witness.vary.bit_count() == d + 1 and witness.base & witness.vary == 0
        # Face differencing keeps exactly the monomials containing every
        # varied coordinate and no fixed-zero coordinate.
        delta = sum(c for mask, c in images[witness.gate].items()
                    if mask & witness.vary == witness.vary and not mask & ~(witness.base | witness.vary))
        assert delta == witness.difference and delta % witness.prime
        counts["literal face obstructions"] += 1
    assert (actual.integer_images is not None) == (universal and not modulo_obstruction)
    if actual.integer_images is not None:
        assert list(actual.integer_images) == images
        counts["integer images checked at all named wires"] += len(images)
    counts["modular wire audits"] += 1
    return images, modulo_obstruction


def circuit_boundaries():
    counts = Counter()
    menus = ((1, (2,)), (1, (3,)), (2, (2,)), (2, (3,)), (2, (2, 3)),
             (3, (2, 3)), (3, (5,)), (3, (3,)),
             (3, (11,)), (4, (2, 7)), (4, (3, 5)), (4, (2, 3, 5)),
             (5, (3, 7)), (5, (2, 3, 5)))
    for d, primes in menus:
        m = prod(primes)
        for final in ("mux", "xor", "and"):
            limit = 2**d if final == "mux" else 2**(d - 1)
            needed = m // gcd(m, 2) if final == "xor" else m
            universal = needed > limit
            circuit = address_circuit(d, min(needed, limit), final)
            images, obstruction = checked_audit(circuit, d, primes, universal, counts)
            top = (1 << circuit.sites) - 1
            factor = 2 if final == "xor" else 1
            assert abs(images[-1][top]) == factor * min(needed, limit)
            assert all(top not in image for image in images[:-1])
            assert obstruction == universal
            # Make the selector an existing address bit. The gate library
            # stays the same but now every named integer image has degree <=d.
            parents, table = circuit.gates[-1]
            circuit.gates[-1] = (tuple(0 if parent == d else parent for parent in parents), table)
            accepted, failure = checked_audit(circuit, d, primes, universal, counts)
            assert not failure and all(top not in image for image in accepted)

    # Same output on all 16 inputs. Naming the two binary ANDs exposes a new
    # modular obstruction, while the single ternary multiplexer passes mod 5.
    direct = address_circuit(3, 5, "mux")
    expanded = address_circuit(3, 5, "decomposed mux")
    outputs, direct_failure = checked_audit(direct, 3, (5,), False, counts)
    expanded_images, expanded_failure = checked_audit(expanded, 3, (5,), True, counts)
    assert not direct_failure and expanded_failure
    assert outputs[-1] == expanded_images[-1] and abs(outputs[-1][15]) == 5
    assert {abs(image[15]) for image in expanded_images[:-1] if 15 in image} == {2, 3}

    # The padded XOR ignores its third port. Its two contributing inputs share
    # raw variables with the rest of the circuit.
    low = Circuit(4)
    a = low.gate(6, 0, 1)
    low.gate(6 | (6 << 4), a, 2, 3)
    low_images, failure = checked_audit(low, 3, (5,), True, counts)
    assert not failure and low_images[-1][7] == 4
    # No monitored function on three names can exceed degree three.
    short = Circuit(3)
    a = short.gate(6, 0, 1)
    short.gate(6, a, 2)
    small, failure = checked_audit(short, 3, (2,), True, counts)
    assert not failure and small[-1][7] == 4

    # The first offending coefficient is quartic. Any witness on a three-face
    # must fix the fourth named input to one.
    quartic = Circuit(4)
    pair1 = quartic.gate(8, 0, 1)
    pair2 = quartic.gate(8, 2, 3)
    quartic.gate(8, pair1, pair2)
    images, failure = checked_audit(quartic, 2, (3,), True, counts)
    assert failure and images[-1] == {15: 1}
    return counts


if __name__ == "__main__":
    print("Complete binary spectra", binary_joint_patterns())
    print("Named gate circuits and product thresholds", circuit_boundaries())
