"""Use integer inertia, direct tree adjacencies and rational attainable filters."""

from fractions import Fraction as F
from itertools import combinations
from random import Random

from radius_of_local_gaussian_clause_rounding import (
    continuants, shell_filter, signed_pair_correlation,
)


def sine_sign(x):
    # For x close to .13, 4-8x² > 0 and (4-8x²)²-8 > 0.
    # Compare it to sqrt(6)+sqrt(2) using two exact squarings.
    a = 4-8*x*x
    assert a > 0 and a*a > 8
    return (a*a-8)**2-48


def threshold():
    d = 108
    lo, hi = F(13052619, 10**8), F(13052620, 10**8)
    assert sine_sign(lo) > 0 > sine_sign(hi)
    # Every sector at incidence radius 91 is positive definite at the lower
    # shift. A 47-shell site filter has a negative direction at the upper one.
    for sector, dim in (("site", 46), ("site ports", 45),
                        ("clause", 46), ("clause ports", 46)):
        assert all(v > 0 for v in continuants(d, sector, dim, 2*d*lo))
    assert continuants(d, "site", 47, 2*d*hi)[-1] < 0
    shift = F(5639, 200)
    weights = shell_filter(d, 46, shift)
    rho = signed_pair_correlation(d, weights)
    assert rho < -shift/(2*d)
    assert F(3,16)*(-rho-hi) > F(1, 2**20)
    assert len(weights) == 47 and weights[0] == 1
    # With strictly alternating nonzero coefficients the two independent
    # expressions for the shifted form agree through the final shell.
    b = 2*(d-1)
    norms = [1] + [2*d*b**j for j in range(46)]
    norm = sum(n*f*f for n, f in zip(norms, weights))
    assert (2*d*rho+shift)*norm == norms[-1]*weights[-1]*((1+shift)*weights[-1]+weights[-2])
    return rho, weights


def first_radius(degree):
    lo, hi = F(13052619, 10**8), F(13052620, 10**8)
    for radius in range(47):
        low = continuants(degree, "site", radius+1, 2*degree*lo)
        high = continuants(degree, "site", radius+1, 2*degree*hi)
        if high[-1] < 0:
            return radius
        assert low[-1] > 0
    raise AssertionError("expected an attainable positive margin")


def explicit_ball(degree, radius, clause):
    # For a site center, branch is its first adjacent clause. For a clause
    # center, branch is its first incident variable. Equal branches have the
    # same coefficient; the standard component uses zero-sum branch weights.
    if clause:
        sites = [(0, i) for i in range(3)]
        edges = list(combinations(range(3), 2))
    else:
        sites, edges = [(0, -1)], []
    for v, (level, branch) in enumerate(sites):
        if level >= radius:
            continue
        new_branches = range(degree) if branch < 0 else [branch]*(degree-1)
        for label in new_branches:
            left = len(sites)
            sites.extend([(level+1, label), (level+1, label)])
            edges.extend(((v, left), (v, left+1), (left, left+1)))
    return sites, edges


def local_adjacencies():
    rng = Random(447)
    products = 0
    for d in (2, 3, 5):
        for radius in (1, 2, 3):
            for clause in (False, True):
                sites, edges = explicit_ball(d, radius, clause)
                branches = 3 if clause else d
                for standard in (False, True):
                    branch = [1] * branches
                    if standard:
                        branch = [rng.randrange(-9, 10) for _ in range(branches-1)]
                        branch.append(-sum(branch))
                    for _ in range(6):
                        coeff = [rng.randrange(-8, 9) for _ in range(radius+1)]
                        values = [coeff[j]*(branch[b] if b >= 0 else int(not standard))
                                  for j, b in sites]
                        direct = 2*sum(values[v]*values[w] for v, w in edges)
                        # Integer forms of the four tridiagonal Rayleigh numerators.
                        masses = [sum((branch[b] if b >= 0 else int(not standard))**2
                                      for j, b in sites if j == level)
                                  for level in range(radius+1)]
                        diag0 = (-1 if standard else 2) if clause else 0
                        diagonal = diag0*masses[0]*coeff[0]**2
                        diagonal += sum(n*x*x for n, x in zip(masses[1:], coeff[1:]))
                        start = 2 if standard and not clause else 1
                        links = sum(masses[j]*coeff[j-1]*coeff[j] for j in range(start, radius+1))
                        assert direct == diagonal+2*links
                        products += len(edges)
    return products


def irregular_source(weights, rho):
    from deterministic_local_hyperplanes_on_signed_clauses import ColoredShellForms
    rows = ((17, -71, 149), (-17, 217, 397), (503, -791, -991))
    engine = ColoredShellForms(rows, 108, weights)
    norms = {sum(c*c for c in form.values()) for form in engine.forms.values()}
    assert len(norms) == 1
    norm, = norms
    for row in rows:
        for a, b in combinations(row, 2):
            left, right = engine.forms[abs(a)], engine.forms[abs(b)]
            dot = sum(c*right.get(j, 0) for j, c in left.items())
            assert F(dot if (a < 0) == (b < 0) else -dot, norm) == rho
    word = engine.passing_word()
    assert word is not None and set(word) == set(engine.names)
    assert all(any(word[abs(x)] == (x > 0) for x in row) for row in rows)
    return len(engine.names), engine.color_count


if __name__ == "__main__":
    rho, weights = threshold()
    print("radius 46 certified correlation times 10^12, number of shell weights",
          (rho*10**12).__floor__(), len(weights))
    table = {d: first_radius(d) for d in range(2, 109)}
    print("minimum site radii", {d: table[d] for d in (2, 16, 32, 64, 96, 104, 106, 107, 108)})
    print("literal edge products across four source sectors", local_adjacencies())
    print("irregular degree-108 certificate, named sites and colors", irregular_source(weights, rho))
