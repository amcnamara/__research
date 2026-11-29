"""Exact boundary-avoidance laws, fixed-size slices and semantic rank parameters."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_separated_coefficients_on_native_gap_sources import bits, insert
from zero_loss_moments_on_the_printed_five_row_source import petersen_blocks


def boundary_catalog(rows, budget):
    clauses = [sum(1 << (abs(l)-1) for l in r) for r in rows]
    adj = [sum(1 << j for j, c in enumerate(clauses) if c & a and i != j)
           for i, a in enumerate(clauses)]
    connected = []
    all_events = set()
    for size in range(1, budget+1):
        for choice in combinations(range(len(rows)), size):
            seen = multiple = 0
            for i in choice:
                multiple |= seen & clauses[i]
                seen |= clauses[i]
            assert 8*seen.bit_count() >= 15*size
            boundary = seen & ~multiple
            assert boundary.bit_count() >= 3 and 4*boundary.bit_count() >= 3*size
            all_events.add(boundary)
            active = sum(1 << i for i in choice)
            component = 1 << choice[0]
            current = component
            while current:
                neighbors = 0
                for vertex in bits(current):
                    neighbors |= adj[vertex]
                current = neighbors & active & ~component
                component |= current
            if component == active:
                connected.append((size, boundary))
    return all_events, connected, max(1, max(m.bit_count() for m in adj))


def avoidance(q, boundaries):
    marked = bytearray(1 << q)
    for event in boundaries:
        marked[event] = 1
    for j in range(q):
        bit = 1 << j
        for word in range(1 << q):
            if word & bit and marked[word ^ bit]:
                marked[word] = 1
    return [word for word, bad in enumerate(marked) if not bad]


def laws():
    cycle = [(i+1, 7+i, (i+1) % 6+1) for i in range(6)]
    path = [(2*i+1, 2*i+2, 2*i+3) for i in range(6)]
    disjoint = [(3*i+1, 3*i+2, 3*i+3) for i in range(5)]
    fixtures = [(cycle, 6), (path, 6), (disjoint, 5), (petersen_blocks(), 5)]
    stats = Counter()
    for rows, budget in fixtures:
        q = max(abs(l) for row in rows for l in row)
        all_events, connected, kappa = boundary_catalog(rows, budget)
        admissible = avoidance(q, all_events)
        assert admissible == avoidance(q, (event for _, event in connected))
        weights = Counter(w.bit_count() for w in admissible)
        stats["complete subset tests"] += 1 << q
        stats["connected clause packets"] += len(connected)
        for k in range(1, q):
            assert weights[k]*comb(q, k-1) <= weights[k-1]*comb(q, k)
            stats["nested fixed-size probabilities"] += 1
        for p in (Fraction(1, 16), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8)):
            prob = sum(count*p**k*(1-p)**(q-k) for k, count in weights.items())
            pricing = prod(1-p**b.bit_count() for _, b in connected)
            assert prob >= pricing > 0
            stats["exact positive association inequalities"] += 1
        for k in range(1, q//3+1):
            p = Fraction(2*k, q)
            prob = sum(count*p**j*(1-p)**(q-j) for j, count in weights.items())
            tail = sum(comb(q,j)*p**j*(1-p)**(q-j) for j in range(k))
            assert Fraction(weights[k], comb(q, k)) >= prob-tail
            stats["Bernoulli-to-fixed-size transfers"] += 1
        a = 4*kappa
        for ell in (4, 5, 6):
            p = Fraction(1, 2**(4*ell))
            assert a*Fraction(1, 2**(3*ell)) <= Fraction(1, 2)
            mass = sum(p**b.bit_count() for _, b in connected)
            assert mass <= len(rows)*(1+a+a*a+2*a**3)*p**3
            stats["cubic mass bounds"] += 1
    return stats


def rank_controls():
    rng = Random(448)
    stats = Counter()
    templates = [[(1, 2, 3)], [(1, 2, 3), (3, 4, 5)],
                 [(1, 2, 3), (3, 4, 5), (5, 6, 7)],
                 [(1, 2, 3), (1, 4, 5), (1, 6, 7)]]
    for plain in templates:
        q = max(max(r) for r in plain)
        all_events, _, _ = boundary_catalog(plain, len(plain))
        monomials = [w for w in avoidance(q, all_events) if w.bit_count() <= 3]
        for _ in range(8):
            rows = [tuple(l*(-1 if rng.getrandbits(1) else 1) for l in r) for r in plain]
            masks = literal_masks(rows)
            solutions = [w for w in range(1 << q) if loss(masks, w) == 0]
            basis = {}
            for monomial in monomials:
                vector = sum(1 << i for i, w in enumerate(solutions) if w & monomial == monomial)
                assert insert(vector, basis)
                stats["independent evaluations on genuine satisfying words"] += 1
                if any(sum(bool(monomial & (1 << (v-1))) for v in row) >= 2 for row in plain):
                    stats["retained monomials with a nearby pair"] += 1
    return stats


def sharp_disjoint_scopes():
    stats = Counter()
    for w in (2, 3):
        for m in (4, 8, 16, 32):
            q = w*m
            coefficients = [1]
            for _ in range(m):
                updated = [0] * (len(coefficients)+w-1)
                for i, val in enumerate(coefficients):
                    for j in range(w):
                        updated[i+j] += val*comb(w, j)
                coefficients = updated
            for k in range(1, min(len(coefficients), q//2+1)):
                p = Fraction(k, q)
                actual = Fraction(coefficients[k], comb(q, k))
                assert actual <= (q+1)*(1-p**w)**m
                if w == 2:
                    assert coefficients[k] == (1 << k)*comb(m, k)
                stats["disjoint boundary slice densities"] += 1
    return stats


def native_family_parameters():
    delta = 6*8192+2
    a = 4*3*(delta-1)
    cost = delta*(1+a+a**2+2*a**3)
    lam = Fraction(1, 1 << 173)
    density = Fraction(1, 1 << 280)
    assert cost < 2**78 and density <= lam/(65536*cost)
    stats = Counter()
    for shift in (600, 850, 1200):
        for q in (2**shift-33, 2**shift, 2**shift+65):
            k, r = int(density*q), int(lam*q/64)
            rho = Fraction(k, q)
            assert k >= 4 and 3*(k+2*r)+1 <= 3*lam*q/8
            assert (2*a)**4 * (2*rho)**3 <= 1
            assert 16*cost*q*rho**3 <= Fraction(k, 8)
            gain = r*rho**2/16
            error = 16*cost*q*rho**3
            assert gain-error >= gain/2 >= Fraction(q, 2**747)
            stats["literal source-parameter budgets"] += 1
            if q == 2**1200:
                assert gain/2 == 2**456
    return stats


if __name__ == "__main__":
    print("Boundary families on independent sites and fixed-weight slices", laws())
    print("Rank of retained monomials including neighboring pairs", rank_controls())
    print("Sharp pair and triple controls", sharp_disjoint_scopes())
    print("Asymptotic inequalities at the original constants", native_family_parameters())
