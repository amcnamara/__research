"""Exact checks for common NAE words in small measurement dimensions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def qubit_checks():
    # Axis 0 is scalar, axes 1,2,3 are distinct Bloch lines.
    types = list(product(range(4), (-1, 1)))
    checks = 0
    for triple in product(types, repeat=3):
        if len({axis for axis, _ in triple if axis}) > 1:
            continue
        rounded = Counter(tuple(sign * (coin if axis else 1) for axis, sign in triple)
                          for coin in (-1, 1))
        eigenvalues = [(-sign, sign) if axis else (sign, sign) for axis, sign in triple]
        assert rounded == Counter(zip(*eigenvalues))
        checks += 1
    return checks


def four_dimensional_checks():
    columns = [col for col in product((-1, 1), repeat=4) if abs(sum(col)) in (0, 4)]
    checks = 0
    for triple in product(columns, repeat=3):
        axes = [tuple(s * col[0] for s in col) for col in triple]
        scalar = (1, 1, 1, 1)
        unique = tuple(sorted(set(axes) - {scalar}))
        outputs = []
        for seed in product((-1, 1), repeat=len(unique)):
            axes_to_signs = dict(zip(unique, seed))
            axes_to_signs[scalar] = 1
            outputs.append(tuple(col[0] * axes_to_signs[axis] for col, axis in zip(triple, axes)))
        eigensigns = tuple(zip(*triple))
        for i, j in combinations(range(3), 2):
            expected = Fraction(sum(s[i] * s[j] for s in eigensigns), 4)
            actual = Fraction(sum(s[i] * s[j] for s in outputs), len(outputs))
            assert expected == actual
        trace_loss = Fraction(sum(len(set(s)) == 1 for s in eigensigns), 4)
        rounded_loss = Fraction(sum(len(set(s)) == 1 for s in outputs), len(outputs))
        assert trace_loss == rounded_loss
        assert all((len(set(s)) == 1) <= 4 * trace_loss for s in outputs)
        checks += 1
    return checks


def nonscalar_qutrit_checks():
    # Conditional on two signs of one kind and one of the other, exchangeability
    # fixes the pair moments. Test both possible sign counts separately.
    checks = 0
    for triple in product(product(range(3), (-1, 1)), repeat=3):
        eigenwords = [tuple(sign * (-1 if ray == basis else 1) for ray, sign in triple)
                      for basis in range(3)]
        for pattern in ((1, 1, -1), (1, -1, -1)):
            rounded = [tuple(sign * p[ray] for ray, sign in triple)
                       for p in set(permutations(pattern))]
            for i, j in combinations(range(3), 2):
                assert sum(s[i] * s[j] for s in rounded) == sum(s[i] * s[j] for s in eigenwords)
            assert sum(len(set(s)) == 1 for s in rounded) == sum(len(set(s)) == 1 for s in eigenwords)
            checks += 1
    return checks


def peres_rays():
    # Absolute coordinate 2 denotes sqrt(2). The first nonzero coordinate is positive.
    rays = set()
    for pattern in ((0, 0, 1), (0, 1, 1), (0, 1, 2), (1, 1, 2)):
        for magnitudes in set(permutations(pattern)):
            for signs in product((-1, 1), repeat=3):
                ray = tuple(a * s for a, s in zip(magnitudes, signs))
                if next(a for a in ray if a) > 0:
                    rays.add(ray)
    return sorted(rays)


def orthogonal(first, second):
    integer = radical = 0
    for a, b in zip(first, second):
        term = a * b
        if abs(term) == 2:
            radical += term // 2
        elif abs(term) == 4:
            integer += term // 2
        else:
            integer += term
    return integer == radical == 0


def sat_word(clauses):
    """Branch on a shortest residual clause and propagate forced literals."""
    if not clauses:
        return set()
    branch = min(clauses, key=len)
    if not branch:
        return None
    for literal in branch:
        residual = [tuple(x for x in clause if x != -literal)
                    for clause in clauses if literal not in clause]
        solution = sat_word(residual)
        if solution is not None:
            return solution | {literal}
    return None


def peres_guard_checks():
    rays = peres_rays()
    ids = range(1, len(rays) + 1)
    edges = {(i, j) for i, j in combinations(ids, 2) if orthogonal(rays[i - 1], rays[j - 1])}
    bases = [triple for triple in combinations(ids, 3) if all(
        pair in edges for pair in combinations(triple, 2))]
    clauses = bases + [(-i, -j) for i, j in sorted(edges)]
    assert len(rays) == 33 and len(bases) == 16 and sat_word(clauses) is None
    # Check a word incurring exactly one violation in the entire guard.
    one_error_word = sat_word(clauses[1:])
    assert one_error_word is not None
    positives = {lit for lit in one_error_word if lit > 0}
    errors = sum(not any((abs(lit) in positives) == (lit > 0) for lit in clause)
                 for clause in clauses)
    assert errors == 1
    return len(rays), len(edges), len(bases), sorted(positives)


def check_compiler_rows():
    checks = 0
    for width in (5, 6):
        for bits in product((False, True), repeat=width):
            splits = []
            for private in product((False, True), repeat=width - 3):
                rows = [(bits[0], bits[1], private[0])]
                rows.extend((not private[i-1], bits[i+1], private[i])
                            for i in range(1, len(private)))
                rows.append((not private[-1], bits[-2], bits[-1]))
                splits.append(sum(not any(row) for row in rows))
            assert min(splits) == (not any(bits))
            # All eigenwords passing the guard extend by the prefix functions.
            if any(bits):
                private = [not any(bits[:i+2]) for i in range(width-3)]
                rows = [(bits[0], bits[1], private[0])]
                rows.extend((not private[i-1], bits[i+1], private[i])
                            for i in range(1, len(private)))
                rows.append((not private[-1], bits[-2], bits[-1]))
                for a, b, c in rows:
                    selector = not (a or b)
                    for test in ((a, b, selector), (not selector, c, False)):
                        assert len(set(test)) == 2
                        assert len({not bit for bit in test}) == 2
            checks += 1
    return checks


def zeno_path_checks():
    checks = 0
    for length in (2, 4, 8, 16, 32):
        arc = []
        for j in range(length + 1):
            t = Fraction(j, length)
            arc.append(((1-t*t)/(1+t*t), 2*t/(1+t*t)))
        path = arc + [(-s, c) for c, s in arc[1:]]
        # Condition on first outcome +1. All path outcomes refer to the
        # moving axis, so endpoint +1 for the -Z axis means physical Z is -1.
        distribution = {1: Fraction(1), -1: Fraction(0)}
        correlation = Fraction(1)
        for first, second in zip(path, path[1:]):
            overlap = sum(a*b for a, b in zip(first, second))
            correlation *= overlap
            distribution = {u: sum(m*(1+s*u*overlap)/2 for s, m in distribution.items())
                            for u in (-1, 1)}
        assert distribution[-1] == (1-correlation)/2 <= Fraction(2, length)
        for witness in product((-1, 1), repeat=4):
            for sites in combinations(range(4), 3):
                for signs in product((-1, 1), repeat=3):
                    if len({s*witness[i] for i, s in zip(sites, signs)}) == 1:
                        continue
                    split_loss = Fraction(0)
                    x_spacer_loss = Fraction(0)
                    for endpoint, mass in distribution.items():
                        word = [1 if w == 1 else -endpoint for w in witness]
                        fails = len({s*word[i] for i, s in zip(sites, signs)}) == 1
                        split_loss += mass*fails
                        x_spacer_loss += Fraction(fails, 2)
                    assert split_loss <= distribution[-1] and x_spacer_loss <= Fraction(1, 2)
                    checks += 1
    return checks


if __name__ == "__main__":
    print("Commuting qubit contexts reproducing complete local laws:", qubit_checks())
    print("Nonscalar qutrit signed contexts and exchangeability cases:", nonscalar_qutrit_checks())
    print("Scalar/balanced four-dimensional contexts reproducing pair moments and NAE loss:",
          four_dimensional_checks())
    print("Peres rays, orthogonal pairs, bases, and true ray IDs in a one-error word:",
          *peres_guard_checks())
    print("Five- and six-literal guard rows, including the balanced lift:", check_compiler_rows())
    print("Signed planted triples over rational paths and a single X spacer:", zeno_path_checks())
