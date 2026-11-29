"""Construct a named strict pass after cubic-class branching and print both class-size reductions."""

from collections import defaultdict
from itertools import product
from random import SystemRandom

from finite_signed_triangle_rounding import conditional_hyperplane, hyperplane_word, triangle_gram
from signed_population_classes_on_robust_row_inputs import loss, recognize


def grouped_corners(clauses):
    """Index each physical false corner by its scope and sign parity."""
    rows = defaultdict(lambda: ([], []))
    for clause in clauses:
        ordered = tuple(sorted(clause, key=abs))
        scope = tuple(map(abs, ordered))
        rows[scope][sum(x < 0 for x in ordered) % 2].append(ordered)
    reference = 1+max(v for scope in rows for v in scope)
    return rows, reference


def paired_triangle(left, right, reference):
    common = tuple(x for x, y in zip(left, right) if x == y)
    return (*common, reference) if common else left


def split_pairs(clauses):
    """Separate unbalanced cubic scopes and convert each balanced even/odd pair to an NAE triangle."""
    rows, reference = grouped_corners(clauses)
    fixed, triangles = [], []
    for even, odd in rows.values():
        if len(even) != len(odd):
            fixed.extend(even+odd)
            continue
        for left, right in zip(even, odd):
            triangles.append(paired_triangle(left, right, reference))
    return tuple(fixed), tuple(triangles), reference


def pinned_triangles(triangles, pins, reference):
    keep = []
    for tri in triangles:
        replaced = tuple((-reference if pins[abs(lit)] ^ (lit < 0) else reference)
                         if abs(lit) in pins else lit for lit in tri)
        if any(-v in replaced for v in replaced):
            continue
        if len(set(replaced)) == 1:
            return None
        keep.append(replaced)
    return tuple(keep)


def cubic_pass(clauses, *, class_budget=None, trials=32, coins=None, deterministic=False):
    """On YES, including a permitted cubic branch, return a scored pass with probability ≥1−(14/15)^trials."""
    clauses = tuple(clauses)
    classes = recognize(clauses)
    fixed, triangles, reference = split_pairs(clauses)
    touched = sorted({classes.index[abs(v)] for row in fixed for v in row})
    if class_budget is not None and len(touched) > class_budget:
        return None
    if coins is None:
        coins = SystemRandom()
    domains = []
    for c in touched:
        size = len(classes.members[c])
        if c in classes.parity:
            domains.append((0, 1))
        else:
            domains.append((0, size) if size >= 5 else range(size+1))
    for values in product(*domains):
        pins = {v: int(j < h) ^ classes.gauge[v] for c, h in zip(touched, values)
                for j, v in enumerate(classes.members[c])}
        if loss(fixed, pins):
            continue
        remaining = pinned_triangles(triangles, pins, reference)
        if remaining is None:
            continue
        def read_word(bits):
            root = bits.get(reference, 0)
            word = {v: pins.get(v, bits.get(v, 0) ^ root) for v in classes.index}
            return word if 32*loss(clauses, word) < 3*len(clauses) else None
        free = sorted({abs(v) for t in remaining for v in t if abs(v) != reference})
        if pins and len(free) <= 14:
            for bits in product((0, 1), repeat=len(free)):
                word = read_word(dict(zip(free, bits)))
                if word is not None:
                    return word
            continue
        vectors, _ = triangle_gram(remaining)
        if vectors is None:
            continue
        if deterministic:
            # Cheap coordinate cuts often reach the target before exact derandomization.
            for j in range(len(vectors)):
                word = read_word({v: int(row[j] < 0) for v, row in vectors.items()})
                if word is not None:
                    return word
            if len(free) <= 14:
                for bits in product((0, 1), repeat=len(free)):
                    word = read_word(dict(zip(free, bits)))
                    if word is not None:
                        return word
                continue
            word = read_word(conditional_hyperplane(vectors, remaining))
            if word is not None:
                return word
        else:
            for _ in range(trials):
                word = read_word(hyperplane_word(vectors, coins))
                if word is not None:
                    return word
                if not remaining:
                    break
    return None


def cloned_literal(literal, index, copies):
    site = (abs(literal)-1)*copies+index+1
    return site if literal > 0 else -site


def full_cubic_lift(clauses, copies):
    if type(copies) is not int or copies < 1:
        raise ValueError("the number of copies must be positive")
    for clause in clauses:
        for indices in product(range(copies), repeat=3):
            yield tuple(cloned_literal(v, i, copies) for v, i in zip(clause, indices))


def nae_latin_lift(clauses, copies):
    """The t²-scope balanced lift has optimum t² times the proper input's minimum."""
    if type(copies) is not int or copies < 1:
        raise ValueError("the number of copies must be positive")
    clauses = tuple(clauses)
    reference = 1+max(abs(v) for row in clauses for v in row)
    for a, (x, y, z) in enumerate(clauses):
        helper = reference+1+a
        for tri in ((x, y, helper), (-helper, z, reference)):
            for i, j in product(range(copies), repeat=2):
                copied = tuple(cloned_literal(v, k, copies) for v, k in zip(tri, (i, j, (i+j) % copies)))
                yield copied
                yield tuple(-v for v in copied)
