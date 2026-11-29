"""Construct a named strict pass on a corrupted ternary support from the received clauses."""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb

from certified_moment_bounds_for_edited_ordinary_clauses import (
    ScoreBounds, integer_target, optimize_moments, score_candidates, uniform_word,
)
from finite_signed_triangle_rounding import integer_vectors, ldlt_or_direction
from hidden_population_symmetry_and_literal_majority import majority_result
from mixed_nae_rounding_at_the_original_clause_cutoff import GaussianQuantiles, conditional_mixed_word
from signed_population_classes_on_robust_row_inputs import loss


def sufficient_parameters(edit_rate, reference_density=1):
    """Return a pin budget, support discrepancy, score tolerance and finite rounding margin."""
    rate, density = F(edit_rate), F(reference_density)
    if not 0 <= rate < F(3, 4) or density < 1:
        raise ValueError("need an edit rate below three quarters and a density bound at least one")
    gap = F(3, 32) - rate / 8
    a = (1-rate)*gap/8
    return ceil(96*density/a**12), a**12/72, a**6/8, gap


def conditioned_gram(moments, n, pins, bits):
    """Anchor and all singleton vectors after conditioning on a named bit pattern."""
    if len(set(pins)) != len(pins) or not 0 <= bits < 1 << len(pins):
        raise ValueError("expected distinct pins and a fitting bit pattern")
    expansion = [(0, 1)]
    for j, i in enumerate(pins):
        if not 0 <= i < n:
            raise ValueError("pin index out of range")
        sign = -1 if bits >> j & 1 else 1
        expansion += [(s ^ (1 << i), sign*c) for s, c in expansion]
    mass = sum(c*moments[s] for s, c in expansion)
    if mass < 0:
        raise ValueError("negative conditioning mass")
    if not mass:
        return None
    indices = [0] + [1 << i for i in range(n)]
    return [[F(sum(c*moments[a ^ b ^ s] for s, c in expansion), mass)
             for b in indices] for a in indices]


def anchored_vectors(names, gram, margin):
    """Rational regularization and integer vectors, including a distinct positive anchor."""
    margin = F(margin)
    if not 0 < margin <= 1:
        raise ValueError("expected a positive rounding margin at most one")
    n = len(names)+1
    eps = (margin/16)**2
    shifted = [row.copy() for row in gram]
    for i in range(n):
        shifted[i][i] += eps
    factor, _ = ldlt_or_direction(shifted)
    if factor is None:
        raise ValueError("conditioned Gram failed its positivity check")
    root = max(names)+1
    vectors = integer_vectors(factor, 1+eps, ceil(32*n/margin))
    return dict(zip([root, *names], vectors)), root


def decoded_word(bits, names, root):
    return {v: bits[v] ^ bits[root] for v in names}


def round_branch(clauses, names, gram, margin):
    """Derandomize a common Gaussian hyperplane on all original and replacement clauses."""
    vectors, root = anchored_vectors(names, gram, margin)
    n = len(vectors)
    for j in range(n):
        bits = {v: int(vec[j] < 0) for v, vec in vectors.items()}
        word = decoded_word(bits, names, root)
        if 32*loss(clauses, word) < 3*len(clauses):
            return word
    tests = [(*row, root) for row in clauses]
    grid = GaussianQuantiles(256*n/F(margin))
    atoms = (grid.quantile(i) for i in range(grid.mesh))
    bits = conditional_mixed_word(vectors, tests, atoms)
    return decoded_word(bits, names, root)


def strict_score(clauses, level, *, pin_budget, accuracy, margin, step_limit=None,
                 enumerate_small=True):
    """Always score an actual named word. With a full budget the theorem gives strict passage."""
    if pin_budget < 0 or level < 3+pin_budget or F(accuracy) <= 0 or not 0 < F(margin) <= 1:
        raise ValueError("need valid finite margins and a degree-six functional after pins")
    clauses = tuple(tuple(row) for row in clauses)
    majority = majority_result(clauses)
    names = sorted(majority.word)
    m = len(clauses)
    hi, word = score_candidates(clauses, [majority.word, uniform_word(clauses),
                                          dict.fromkeys(names, 0), dict.fromkeys(names, 1)])
    if 32*hi < 3*m:
        return ScoreBounds(0, hi, word, "scored initial word", 0)
    if len(names) <= level or (enumerate_small and len(names) <= 12):
        candidates = (dict(zip(names, bits)) for bits in product((0, 1), repeat=len(names)))
        word = min(candidates, key=lambda x: loss(clauses, x))
        cost = loss(clauses, word)
        return ScoreBounds(cost, cost, word, "finite enumeration", 0)
    target = integer_target(clauses, names)
    upper, _, mu, rounds = optimize_moments(names, target, m, level, 8*F(accuracy),
                                            step_limit, known_upper=1)
    lower = max(0, ceil(m*(1-upper)/8))
    if 32*lower < 3*m:
        for size in range(min(len(names), pin_budget)+1):
            for pins in combinations(range(len(names)), size):
                for bits in range(1 << size):
                    gram = conditioned_gram(mu, len(names), pins, bits)
                    if gram is None:
                        continue
                    candidate = round_branch(clauses, names, gram, margin)
                    cost = loss(clauses, candidate)
                    if cost < hi:
                        hi, word = cost, candidate
                    if 32*hi < 3*m:
                        return ScoreBounds(lower, hi, word, "conditioned hyperplane", rounds)
    return ScoreBounds(lower, hi, word, "conditioned hyperplane", rounds)


def sparse_subset(scopes, names, size):
    """Choose a fixed-size set with at most the uniform expected number of internal scopes."""
    if not 0 <= size <= len(names):
        raise ValueError("hard subsystem does not fit")
    chosen, rejected = set(), set()
    for i, v in enumerate(names):
        left = len(names)-i-1
        def expectation(put_in):
            need = size-len(chosen)-int(put_in)
            if not 0 <= need <= left:
                return len(scopes)+1
            included = chosen | ({v} if put_in else set())
            excluded = rejected | (set() if put_in else {v})
            value = F(0)
            for scope in scopes:
                if excluded.isdisjoint(scope):
                    k = sum(u not in included for u in scope)
                    if k <= need:
                        value += F(comb(need, k), comb(left, k))
            return value
        (chosen if expectation(True) < expectation(False) else rejected).add(v)
    return chosen


def gauge_positive(clauses):
    """Rename literal polarities so at least one eighth of the proper rows are all positive."""
    names = sorted({abs(lit) for row in clauses for lit in row})
    gauge = {}
    for v in names:
        def expected(sign):
            gauge[v] = sign
            return sum(1 << sum(abs(lit) in gauge for lit in row) for row in clauses
                       if all(abs(lit) not in gauge or gauge[abs(lit)]*lit > 0 for lit in row))
        positive, negative = expected(1), expected(-1)
        gauge[v] = 1 if positive >= negative else -1
    return tuple(tuple(gauge[abs(lit)]*lit for lit in row) for row in clauses)


def connecting_rows(names, rows, together=()):
    """A spanning set of rows after contracting the connected hard subsystem."""
    parent = {v: v for v in names}
    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    group = tuple(together)
    for v in group:
        parent[v] = group[0]
    tree = []
    for row in rows:
        parts = {find(v) for v in row}
        if len(parts) > 1:
            root = min(parts)
            for v in parts:
                parent[v] = root
            tree.append(row)
    if len({find(v) for v in names}) != 1:
        raise ValueError("expected a connected support")
    return tree


def embed_hard_rows(scopes, hard_clauses, *, prepaid=0):
    """Return a positive original and a received simple connected print with exact hard optimum.

    Up to prepaid original scopes may be exchanged from the given host. Their two-sided
    moment-discrepancy cost is at most twice this number divided by the host size.
    """
    scopes = tuple(tuple(sorted(row)) for row in scopes)
    hard = tuple(tuple(sorted(row, key=abs)) for row in hard_clauses)
    if not scopes or not hard or any(len(row) != 3 or len(set(map(abs, row))) != 3 or
                                     any(type(v) is not int or not v for v in row)
                                     for row in scopes+hard):
        raise ValueError("expected proper triples")
    if any(row[0] <= 0 for row in scopes) or len(set(scopes)) != len(scopes):
        raise ValueError("expected a simple unsigned host")
    hard_scopes = tuple(tuple(map(abs, row)) for row in hard)
    if len(set(hard_scopes)) != len(hard):
        raise ValueError("expected one hard clause per scope")
    names = sorted({v for row in scopes for v in row})
    old_hard = sorted({v for row in hard_scopes for v in row})
    connecting_rows(old_hard, hard_scopes)
    host_tree = set(connecting_rows(names, scopes))
    sites = sparse_subset(scopes, names, len(old_hard))
    rename = dict(zip(old_hard, sorted(sites)))
    hard = tuple(tuple(rename[abs(v)]*(1 if v > 0 else -1) for v in row)
                 for row in gauge_positive(hard))
    external = [row for row in scopes if any(v not in sites for v in row)]
    tree = connecting_rows(names, external, sites)
    keep = len(scopes)-len(hard)
    if not len(tree) <= keep <= len(external):
        raise ValueError("need capacity for the hard rows and a spanning set")
    tree_set = set(tree)
    filler = tuple(tree+[row for row in external if row not in tree_set][:keep-len(tree)])
    positive = [row for row in hard if all(v > 0 for v in row)]
    if not 0 <= prepaid <= len(positive):
        raise ValueError("insufficient all-positive hard rows for the requested overlap")
    original = set(scopes)
    new = set(positive[:prepaid])-original
    removable = sorted(original-set(filler)-host_tree-set(positive[:prepaid]))
    if len(removable) < len(new):
        raise ValueError("insufficient unprotected host rows")
    original.difference_update(removable[:len(new)])
    original.update(new)
    return tuple(sorted(original)), filler+hard, tuple(sorted(sites))
