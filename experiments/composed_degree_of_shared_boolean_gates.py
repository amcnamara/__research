"""Multilinear gate values, native sections and explicit truth-table extension clauses."""


def add(left, right, prime, factor=1):
    result = dict(left)
    for support, value in right.items():
        result[support] = (result.get(support, 0)+factor*value) % prime
        if not result[support]:
            del result[support]
    return result


def multiply(left, right, prime):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            support = a | b
            result[support] = (result.get(support, 0)+x*y) % prime
    return {m: x for m, x in result.items() if x}


def value(poly, word, prime):
    return sum(x for m, x in poly.items() if word & m == m) % prime


def truth_coefficients(arity, table, prime):
    coefficients = [table >> i & 1 for i in range(1 << arity)]
    for i in range(arity):
        bit = 1 << i
        for mask in range(1 << arity):
            if mask & bit:
                coefficients[mask] = (coefficients[mask]-coefficients[mask ^ bit]) % prime
    return coefficients


def gate_image(parents, table, prime):
    result = {}
    for mask, c in enumerate(truth_coefficients(len(parents), table, prime)):
        if c:
            term = {0: c}
            for j, p in enumerate(parents):
                if mask >> j & 1:
                    term = multiply(term, p, prime)
            result = add(result, term, prime)
    return result


def compose(initial, gates, prime, cap=None):
    """Names and gate addresses are zero-based. Return the first excess coefficient."""
    images = list(initial)
    for parents, table in gates:
        p = gate_image([images[j] for j in parents], table, prime)
        if cap is not None:
            witness = next((m for m in p if m.bit_count() > cap), None)
            if witness is not None:
                return images, (len(images), witness, p[witness])
        images.append(p)
    return images, None


def evaluate_gates(initial, gates):
    values = list(initial)
    for parents, table in gates:
        key = sum(values[i] << j for j, i in enumerate(parents))
        values.append(table >> key & 1)
    return values


def row_failure(images, row, prime):
    f = {0: 1}
    for lit in row:
        x = images[abs(lit)-1]
        f = multiply(f, add({0: 1}, x, prime, -1) if lit > 0 else x, prime)
    return f


def defining_rows(parents, table, child):
    for pattern in range(1 << len(parents)):
        row = [-(v+1) if pattern >> j & 1 else v+1 for j, v in enumerate(parents)]
        expected = table >> pattern & 1
        yield (*row, child+1 if expected else -(child+1))


def raw_names(n):
    return [{1 << j: 1} for j in range(n)]


def native_images(rows, decorated, anchor, prime):
    raw = max(abs(l) for row in rows for l in row)
    raw_images = raw_names(raw)
    root = {0: 1} if anchor else {}
    result = [*raw_images, root]
    for row in rows:
        u, v = [raw_images[lit-1] if lit > 0 else add({0: 1}, raw_images[-lit-1], prime, -1)
                for lit in row[:2]]
        path = [{}, u, add(add(u, v, prime), multiply(u, v, prime), prime, -1), {0: 1}]
        if anchor:
            path = [add({0: 1}, z, prime, -1) for z in path]
        for left, right in zip(path, path[1:]):
            result.extend((right, {0: 1}, {0: 1}))
            if decorated:
                result.append(add({0: 1}, left, prime, -1))
        result.append({})
    return result
