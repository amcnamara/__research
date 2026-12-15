"""Passive signed histories: the visible source and the noisy hidden label."""
from itertools import combinations

from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import rhs, slot
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity


def parity_rows(names, k, bit):
    """Forbid exactly the opposite local assignments, padded to three names."""
    for mask in range(1 << len(names)):
        if parity(mask) != bit:
            yield from ternary(tuple(-x if mask >> i & 1 else x
                                     for i, x in enumerate(names)), k)


def affine_body(n, equations):
    return HashBody(n, [row for names, b in equations for row in parity_rows(names, n, b)])


def training_body(A, labels):
    """Six measurements on two hidden bits, at most two mismatches.

    Every public name, including the six residual bits, enters the hash and tag.
    """
    assert len(A) == 6 and all(a in range(4) for a in A)
    clauses = [tuple(-v for v in triple) for triple in combinations(range(3, 9), 3)]
    for i, a in enumerate(A):
        names = (i+3,)+tuple(1+j for j in range(2) if a >> j & 1)
        clauses.extend(parity_rows(names, 8, labels >> i & 1))
    return HashBody(8, clauses)


def read_source(p, trial):
    """Use the public old-name locations and signed offsets, withholding clauses."""
    origin = {v: i+1 for i, v in enumerate(p.old)}
    active = dict((j, (a, b)) for j, a, b in trial[p.mark:])
    rows = set()
    for loc in combinations(p.old, 3):
        for mask in range(8):
            row = tuple(-v if mask >> i & 1 else v for i, v in enumerate(loc))
            j = p.n+slot(p.n, row)
            if active.get(j, rhs(row, False)) != rhs(row, False):
                assert active[j] == rhs(row, True)
                rows.add(tuple((-1 if v < 0 else 1)*origin[abs(v)] for v in row))
    return rows


def original_affine(n, rows):
    """Read disjoint or overlapping three-name parity tables from activated rows."""
    groups = {}
    for row in rows:
        triple = tuple(map(abs, row))
        b = 1 ^ (sum(v < 0 for v in row) % 2)
        if groups.setdefault(triple, b) != b:
            raise ValueError
    check = set(row for triple, b in groups.items() for row in parity_rows(triple, n, b))
    if check != rows:
        raise ValueError
    return [(sum(1 << i for i in triple), b) for triple, b in groups.items()]


def affine_response(p, arms):
    """One conditional verifier on the received ordered layout, no noisy labels."""
    assert arms[0][p.mark:] == arms[1][p.mark:]
    clauses = read_source(p, arms[0])
    equations = original_affine(p.names, clauses)
    history = tuple(a-1 for i, a, b in arms[0][:p.prefix])
    assert all(arms[y][:p.mark] == tuple((i, a+1, a+1)
               for i, a in enumerate((*history, y))) for y in (0, 1))

    def num(start, length):
        return sum(history[start+i] << i for i in range(length))
    w = p.width_bits
    m = num(0, w) if num(w, w) >= 4 else 0
    for j in range(m):
        row = num(2*w+(p.names+1)*j, p.names+1)
        equations.append((row & ~1, row & 1))
    pivots = {}
    for row, b in equations:
        while row:
            pivot = row.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = (row, b)
                break
            a, c = pivots[pivot]
            row, b = row ^ a, b ^ c
        else:
            if b:
                return None
    x = 0
    for pivot, (row, b) in sorted(pivots.items()):
        x |= (b ^ parity(x & row)) << pivot
    x >>= 1
    mask = num(p.start, p.D)
    bit = parity(mask & p.field.tag(x, p.t)) ^ history[-1]
    return x, bit, p.complete(history, bit, [x])


def passive(p, mask, noisy_label, rng):
    """Wrap one coded example using independent public coins, including dead cases."""
    z = rng.getrandbits(1)
    A = tuple(rng.getrandbits(p.names+1) for _ in range(p.q-1))
    return p.history(rng.randrange(p.q), rng.randrange(p.q), A, mask, z), z ^ noisy_label


def example(p, history, bit):
    mask = sum(history[p.start+j] << j for j in range(p.D))
    return mask, bit ^ history[-1]
