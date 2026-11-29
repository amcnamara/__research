"""Check the native temperature response against literal private and shared-row energies."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from sympy import Poly

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from marked_temperature_response_of_native_parity_rows import COLD, T, mean_from_parity, parity_polynomials
from signed_pair_summaries_on_affine_sat import clauses_for


def literal_profiles(decorated):
    anchor, last, (rows,) = print_native([(1, 2, 3)], decorated)
    masks = literal_masks(rows)
    tables = {}
    kernel = parity_polynomials(decorated)
    for raw, root in product(range(8), range(2)):
        pinned = raw | (root << (anchor-1))
        hist = Counter(loss(masks, pinned | (word << anchor)) for word in range(1 << (last-anchor)))
        polynomial = Poly.from_dict({(i,): c for i, c in hist.items()}, T)
        assert polynomial == kernel.blocks[raw.bit_count()]
        tables[raw, root] = hist
    return rows, tables, 16*(1 << (last-anchor))


def check_numbering(parities, decorated, canonical):
    ordinary = [row for scope, rhs in parities for row in clauses_for((scope,), rhs)]
    anchor, last, blocks = print_native(ordinary, decorated)
    taken = set()
    for clause, block in zip(ordinary, blocks, strict=True):
        names = {abs(lit) for row in block for lit in row}
        private = sorted(v for v in names if v > anchor)
        assert taken.isdisjoint(private)
        taken.update(private)
        rename = {abs(lit): i if lit > 0 else -i for i, lit in enumerate(clause, 1)}
        rename[anchor] = 4
        rename.update((v, i) for i, v in enumerate(private, 5))
        normalized = [tuple(rename[abs(x)]*(1 if x > 0 else -1) for x in row) for row in block]
        assert normalized == canonical
    assert taken == set(range(anchor+1, last+1))
    return ordinary, anchor-1


def direct_shared(parities, decorated, canonical, tables, t):
    clauses, n = check_numbering(parities, decorated, canonical)
    size = len(canonical)
    activity = [t.numerator**e*t.denominator**(size-e) for e in range(size+1)]
    weights = {key: (sum(c*activity[e] for e, c in hist.items()),
                     sum(e*c*activity[e] for e, c in hist.items())) for key, hist in tables.items()}
    partition = marked = wrong = cases = 0
    for word, root in product(range(1 << n), range(2)):
        def bit(lit):
            return ((word >> (abs(lit)-1)) & 1) ^ int(lit < 0)
        broken = sum((sum(map(bit, scope)) & 1) != rhs for scope, rhs in parities)
        flags = [sum(bit(lit) << i for i, lit in enumerate(row)) for row in clauses]
        atoms = [weights[flag, root] for flag in flags]
        mass = prod(z for z, _ in atoms)
        partition += mass
        wrong += broken*mass
        marked += sum(value*(mass//z) for z, value in atoms)
        cases += 1
    fraction = F(wrong, len(parities)*partition)
    assert F(marked, partition*len(clauses)*size) == mean_from_parity(decorated, t, fraction)
    return cases


def coefficient_checks(decorated):
    data = parity_polynomials(decorated)
    p, q = data.numerator, data.denominator
    monotone = p*q.diff()-q*p.diff()
    assert (p.degree(), q.degree(), min(monotone.all_coeffs())) == (
        (9, 12, 4800) if decorated else (19, 23, 90720))
    first = (data.good-data.bad).exquo(Poly((1-T)**4, T))
    assert 16*first.eval(1) == data.good.eval(1)
    _, _, baseline, contrast = data.evaluate(COLD)
    assert 1-10*COLD < contrast < 1 and 0 < baseline < 27*COLD
    assert mean_from_parity(decorated, 1, F(0)) == mean_from_parity(decorated, 1, F(1)) == F(1, 8)
    return p.degree(), q.degree(), min(monotone.all_coeffs())


if __name__ == "__main__":
    fixtures = [
        [((1, 2, 3), 1)],
        [((1, 2, 3), 0), ((1, 2, 3), 1)],
        [((1, 2, 3), 1), ((1, 3, 4), 1), ((2, 3, 4), 0), ((1, 2, 4), 1)],
    ]
    for decorated in (False, True):
        rows, profiles, private = literal_profiles(decorated)
        cases = sum(direct_shared(fixture, decorated, rows, profiles, t)
                    for fixture, t in product(fixtures, (COLD, F(1, 8), F(1, 2), F(7, 8), F(1))))
        print("Decorated, literal private words, whole raw/anchor conditionals, coefficient certificate:",
              decorated, private, cases, coefficient_checks(decorated))
