"""Propose, verify and apply one bounded integer with repeated literal terms."""
from itertools import chain, product

from cluster_counts_before_a_common_signed_row import blocks
from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, Space, gram_screen, moments, pin_tests, progressions,
)
from signed_directions_in_several_numbered_field_rows import untyped


def weighted_offset(rows, ids, weights, q):
    """C = sum a_i x_i, signed. The integer counts literal copies C+neg."""
    basis = Space(q)
    for r in rows:
        basis.add(r)
    row = {(i,): a % q for i, a in zip(ids, weights, strict=True)}
    for pivot in sorted(basis.rows, key=basis.order, reverse=True):
        c = row.get(pivot, 0)
        if c:
            for j, a in basis.rows[pivot].items():
                row[j] = (row.get(j, 0)-c*a) % q
    if any(a for j, a in row.items() if j):
        return None
    neg = sum(max(0, -a) for a in weights)
    return (row.get((), 0)+neg) % q


def certify(projected, ids, weights):
    if len(weights) != len(ids) or len(ids) != len(set(ids)) or not any(weights):
        return None
    residues = {}
    for q in (3, 5):
        r = weighted_offset(projected[q], ids, weights, q)
        if r is None:
            return None
        residues[q] = r
    return residues


def paired(rel, anchor, first, second):
    """Test 2*second = anchor+first, allowing unknown signs of the two names."""
    for a, b in product((1, -1), repeat=2):
        if all((2*b*r.get((second,), 0) - r.get((anchor,), 0)
                - a*r.get((first,), 0)) % 5 == 0 for r in rel):
            yield a, b


def acquire(projected, ids, *, full, log):
    """No component, token bank, layout of the graph or coefficient basis given."""
    groups = blocks({3: projected[3]}, ids)
    odd = [g[0][0] for g in groups if len(g) % 2]
    if len(odd) != 1:
        return None
    root, = odd
    names = {g[0][0] for g in groups}
    log.update(groups=len(groups), root=root, length=len(ids))
    if len(projected[5]) >= len(groups):
        # Use a row with a unit root. Preserve signs within every zero class.
        generator = next((r for r in projected[3] if r.get((root,), 0) % 3), None)
        if generator is None:
            return None
        scale = pow(generator[root,], -1, 3)
        atom = {j: (3*int(full), 1, -1)[scale*generator.get((j,), 0) % 3] for j in names}
        log['method'] = 'single row'
    else:
        # Recognize the oriented three-term dependencies in the other projection.
        atom = {root: 1}
        pairs = 0
        for z in names-{root}:
            for r in names-{root, z}:
                for a, b in paired(projected[5], root, z, r):
                    if z in atom or r in atom:
                        return None
                    atom[z] = 3*a if full else 0
                    atom[r] = 2*b if full else -2*b
                    pairs += 1
        if set(atom) != names:
            return None
        log.update(method='two columns', pairs=pairs)
    c = {j: (2*b-1)*atom[g[0][0]] for g in groups for j, b in g}
    weights = tuple(c[j] for j in ids)
    if not all(abs(v) <= (3 if full else 2) for v in weights) or (full and 0 in weights):
        return None
    residues = certify(projected, ids, weights)
    if residues is None:
        return None
    return weights, residues


def screen(tables, n, ids, answer):
    """One scalar integer, with one entry per actual literal copy."""
    weights, residues = answer
    terms = tuple((i, int(c > 0)) for i, c in zip(ids, weights, strict=True)
                  for _ in range(abs(c)))
    return any(gram_screen(tables, n+1, {}, total=(terms, w))
               for w in range(len(terms)+1)
               if all(w % q == r for q, r in residues.items()))


def trial(tables, n, *, full, log):
    if tables is None:
        return False
    try:
        fields = {q: moments(tables, q) for q in (3, 5)}
        for ids in chain(untyped(tables), progressions(n)):
            projected = {q: f.on(ids) for q, f in fields.items()}
            info = {}
            result = acquire(projected, ids, full=full, log=info)
            if result is not None and not screen(tables, n, ids, result):
                log.update(info)
                return False
    except EmptyTable:
        return False
    return True


def read(m, s, p, t, stats, *, full=True):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, marker) in layouts(m, s, p, t):
        log = stats[layout] = {0: {}, 1: {}}
        n = max(max(k) for k in tensor)+1
        alive = [b for b in (0, 1)
                 if trial(pin_tests(tensor, marker, b), n, full=full, log=log[b])]
        if len(alive) == 1:
            return alive[0]
    return None
