"""Separated satisfying cluster restrictions and true-section conjunction-prefix values."""

from composed_degree_of_shared_boolean_gates import add, multiply, native_images, raw_names, value


def restrict_poly(poly, pins, prime):
    ones = sum(1 << j for j, x in pins.items() if x)
    zeros = sum(1 << j for j, x in pins.items() if not x)
    result = {}
    for term, c in poly.items():
        if not term & zeros:
            result = add(result, {term & ~ones: c}, prime)
    return result


def signal_support(poly):
    sites = 0
    for monomial in poly:
        sites |= monomial
    return sites


def source_signals(rows, mode, anchor, prime):
    q = max(abs(lit) for row in rows for lit in row)
    if mode == "raw":
        return raw_names(q), list(range(q))
    decorated = mode == "decorated"
    signals = native_images(rows, decorated, anchor, prime)
    stride = 13 if decorated else 10
    centers = []
    for i, poly in enumerate(signals):
        support = signal_support(poly)
        if support.bit_count() == 0:
            centers.append(None)
        elif support.bit_count() == 1:
            centers.append(support.bit_length()-1)
        else:
            home = (i-q-1)//stride
            allowed = sum(1 << (abs(l)-1) for l in rows[home])
            assert support & ~allowed == 0
            centers.append(q+home)
    return signals, centers


def local_options(rows, q, center):
    if center < q:
        return ({center: 0}, {center: 1})
    row = rows[center-q]
    options = []
    for mask in range(8):
        pins = {abs(l)-1: mask >> j & 1 for j, l in enumerate(row)}
        if any(pins[abs(l)-1] == int(l > 0) for l in row):
            options.append(pins)
    assert len(options) == 7
    return options


def source_residual(rows, pins):
    residual = {}
    for i, row in enumerate(rows):
        if any(pins.get(abs(l)-1) == int(l > 0) for l in row):
            continue
        reduced = tuple(l for l in row if abs(l)-1 not in pins)
        assert len(reduced) in (2, 3)
        residual[i] = reduced
    binary_sites = [abs(l) for row in residual.values() if len(row) == 2 for l in row]
    assert len(binary_sites) == len(set(binary_sites))
    return residual


def signed_value(images, literal, prime):
    poly = images[abs(literal)-1]
    return poly if literal > 0 else add({0: 1}, poly, prime, -1)


def prefix_program(sequences, old_count):
    """Distinct named prefixes may be reused by several descendant lists."""
    addresses = {}
    gates = []
    paths = []
    for sequence in sequences:
        hist = []
        previous = sequence[0]
        for j, entry in enumerate(sequence[1:], 2):
            prefix = tuple(sequence[:j])
            if prefix not in addresses:
                pattern = int(previous > 0) | (int(entry > 0) << 1)
                parents = (abs(previous)-1, abs(entry)-1)
                gates.append((parents, 1 << pattern))
                addresses[prefix] = old_count+len(gates)
            previous = addresses[prefix]
            hist.append(previous-1)
        paths.append(hist)
    return gates, paths


def classify_prefixes(sequences, paths, signals, centers, cutoff, prime):
    true_values = {}
    low = set()
    high_support = 0
    lengths = []
    for sequence, path in zip(sequences, paths):
        seen = set()
        footprint = 0
        running = {0: 1}
        stopped = False
        for j, lit in enumerate(sequence):
            letter = signed_value(signals, lit, prime)
            if not letter:
                stopped = True
            if not stopped and signal_support(letter):
                seen.add(centers[abs(lit)-1])
                footprint |= signal_support(letter)
            running = multiply(running, letter, prime)
            if j:
                name = path[j-1]
                assert name not in true_values or true_values[name] == running
                true_values[name] = running
        if len(seen) <= cutoff:
            low.update(path)
            assert len({tuple(sorted(true_values[v].items())) for v in path}) <= 8*len(seen)+2
        else:
            high_support |= footprint
        lengths.append(len(seen))
    for name, poly in true_values.items():
        if name in low:
            assert all(m.bit_count() <= 3*cutoff for m in poly)
        else:
            assert not signal_support(poly) & ~high_support
    return true_values, low, high_support, lengths


def packed_word(pins):
    return sum(v << i for i, v in pins.items())


def local_kill_probability(rows, q, center, letter):
    options = local_options(rows, q, center)
    return sum(value(letter, packed_word(pins), 2) == 0 for pins in options), len(options)
