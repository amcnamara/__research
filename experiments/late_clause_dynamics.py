"""Exact late packet projections, retained syndromes, and color comparison checks."""

from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def sign(a, b):
    return (-1)**((a & b).bit_count() % 2)


def span(rows):
    words = {0}
    for row in rows:
        words |= {w ^ row for w in words}
    return words


def project_vector(state, row, rhs, t):
    result = {}
    for left in set(state) | {x ^ row for x in state}:
        right = left ^ row
        if left > right:
            continue
        a = t**left.bit_count()
        b = (-1)**rhs * t**right.bit_count()
        weight = (a*state.get(left, 0) + b*state.get(right, 0))/(a*a+b*b)
        if weight:
            result[left], result[right] = a*weight, b*weight
    return result


def corrected_paths(state, row, rhs, t, dual):
    passing = project_vector(state, row, rhs, t)
    failing = {s: state.get(s, 0)-passing.get(s, 0) for s in set(state) | set(passing)}
    corrected = {s ^ row: sign(dual, s)*a for s, a in failing.items() if a}
    return [passing, corrected]


def x_mass(state, word, size):
    return sum(sign(word, s)*a for s, a in state.items())**2 / size


def parity_checks():
    rng = Random(2505)
    n, size = 5, 32
    candidates = [sum(1 << i for i in tri) for tri in combinations(range(n), 3)]
    point_tests = corrected_tests = 0
    for trial in range(12):
        true = rng.randrange(size)
        rows = rng.sample(candidates, 4)
        conditions = {e: (e & true).bit_count() % 2 for e in rows}
        solutions = [w for w in range(size) if all(sign(w ^ true, e) == 1 for e in rows)]
        basis, used = [], {0}
        for e in rows:
            if e not in used:
                basis.append(e)
                used |= {s ^ e for s in used}
        observed = [rng.choice(rows) for _ in range(5)]
        state, past, factor = {0: Q(1)}, {0}, Q(1)
        for e in observed:
            t = rng.choice([Q(1, 3), Q(2, 3), Q(1)])
            before = sum(a*a for a in state.values())
            state = project_vector(state, e, conditions[e], t)
            after = sum(a*a for a in state.values())
            if e not in past:
                factor /= 1+t**(2*e.bit_count())
                assert after*(1+t**(2*e.bit_count())) <= before
            past |= {x ^ e for x in past}
            assert set(state) <= past
        for w in range(size):
            assert x_mass(state, w, size) <= factor*len(past)/size
            point_tests += 1
        assert sum(x_mass(state, w, size) for w in solutions) <= factor*len(past)/len(used)

        for endpoint in (False, True):
            paths = [{0: Q(1)}]
            if endpoint and trial % 2:
                # An incoming state unrelated to the cold origin.
                paths = [{3: Q(3, 5), 29: Q(-4, 5)}]
            previous = []
            bound = Q(1)
            for e in basis:
                t = Q(1) if endpoint else rng.choice([Q(2, 3), Q(3, 4), Q(4, 5)])
                dual = next(v for v in range(size) if sign(v, e) < 0 and
                            all(sign(v, old) > 0 for old in previous))
                paths = [child for current in paths for child in corrected_paths(current, e, conditions[e], t, dual)]
                previous.append(e)
                # sech(k log t) in exact rational form.
                t_power = t**e.bit_count()
                sech = 2*t_power/(1+t_power*t_power)
                bound *= sech*(1+sech)/2
                assert sum(a*a for path in paths for a in path.values()) == 1
            success = sum(x_mass(path, w, size) for path in paths for w in solutions)
            assert success >= bound
            assert not endpoint or success == 1
            corrected_tests += 1
    return point_tests, corrected_tests


def equality_clicks():
    # Computational coordinates (u_low, u_high, v_low, v_high).
    row_space = sorted(span([5, 10]))
    checks = 0
    for t in (Q(1, 100), Q(1, 5), Q(2, 3), Q(1)):
        eta = (1+2*t*t/(1+t**4))/2
        u, v = (1+eta)/2, (1-eta)/2
        for a, b in product(range(4), repeat=2):
            pending = set(range(16))
            raw = Q(0)
            while pending:
                rep = min(pending)
                orbit = [rep ^ z for z in row_space]
                pending.difference_update(orbit)
                vector = [t**(-z.bit_count()) for z in orbit]
                numerator = sum(s*sign(a | (b << 2), z) for s, z in zip(vector, orbit))**2
                raw += numerator / (16*sum(x*x for x in vector))
            different = (a ^ b).bit_count()
            assert raw == u**(2-different) * v**different
            assert raw >= Q(9, 16) if a == b else raw <= Q(3, 16)
            checks += 1
    return checks


def dephased_transitions():
    size, checked = 8, 0
    for e in (1, 3, 7):
        for dual in range(size):
            if sign(e, dual) > 0:
                continue
            for true_rhs, t, w in product(range(2), (Q(1, 5), Q(3, 4), Q(1)), range(size)):
                input_state = {s: Q(sign(w, s)) for s in range(size)}
                ideal = w ^ dual if (e & w).bit_count() % 2 != true_rhs else w
                paths = corrected_paths(input_state, e, true_rhs, t, dual)
                probability = sum(x_mass(path, ideal, size) for path in paths)/size
                t_power = t**e.bit_count()
                assert probability >= 2*t_power/(1+t_power*t_power)
                assert t != 1 or probability == 1
                checked += 1
    return checked


def trajectory_controls():
    from math import isqrt
    size = 8
    rows = [(3, 1, Q(2, 3)), (6, 0, Q(1, 2)), (5, 1, Q(3, 4))]
    def paths(start_states, steps):
        law = {(s,): Q(1, len(start_states)) for s in start_states}
        for row, _, t in steps:
            new = {}
            for path, mass in law.items():
                s = path[-1]
                if t is None:
                    new[path + (s ^ row,)] = mass
                    continue
                weights = {y: t**(2*y.bit_count()) for y in (s, s ^ row)}
                norm = sum(weights.values())
                for y, weight in weights.items():
                    new[path + (y,)] = mass*weight/norm
            law = new
        return law
    def score(steps, starts, ends):
        forward = paths(starts, steps)
        backward = {path[::-1]: mass for path, mass in paths(ends, reversed(steps)).items()}
        total = Q(0)
        for path, p in forward.items():
            if path not in backward:
                continue
            product_ = p*backward[path]
            root = Q(isqrt(product_.numerator), isqrt(product_.denominator))
            assert root*root == product_
            negative = sum(rhs for x, y, (_, rhs, _) in zip(path, path[1:], steps) if x != y)
            total += (-1)**negative * root
        return total
    count = 0
    for inconsistent in (False, True):
        steps = rows[:-1]+[(5, int(not inconsistent), Q(3, 4))]
        state = {0: Q(1)}
        for row, rhs, t in steps:
            state = project_vector(state, row, rhs, t)
        for mask in range(size):
            palindrome = steps + [(mask, 0, None)] + steps[::-1]
            signed_mass = sum(sign(w, mask)*x_mass(state, w, size) for w in range(size))
            assert score(palindrome, [0], [0]) == signed_mass
            count += 1
    return count


def brooks_controls():
    graphs = edges = 0
    for n in (5, 7, 9, 11, 13):
        # The first case is the Petersen graph, which already has minimum degree three.
        adj = defaultdict(set)
        for x in range(n):
            for u, v in [(x, (x+1) % n), (x, x+n), (x+n, (x+2) % n+n)]:
                adj[u].add(v)
                adj[v].add(u)
        assert all(len(neighbors) == 3 for neighbors in adj.values())
        for root in adj:
            for a, b in combinations(sorted(adj[root]), 2):
                if b in adj[a]:
                    continue
                seen, order, queue = {a, b, root}, [], deque([root])
                while queue:
                    node = queue.popleft()
                    order.append(node)
                    for neighbor in adj[node]:
                        if neighbor not in seen:
                            seen.add(neighbor)
                            queue.append(neighbor)
                if len(seen) == len(adj):
                    break
            else:
                continue
            break
        else:
            raise AssertionError("expected a Brooks triple")
        color = {a: 1, b: 1}
        for node in reversed(order):
            prior = {color[v] for v in adj[node] if v in color}
            assert len(prior) <= 2
            color[node] = next(c for c in (1, 2, 3) if c not in prior)
        assert all(color[u] != color[v] for u in adj for v in adj[u])
        graphs += 1
        edges += sum(map(len, adj.values())) // 2
    return graphs, edges


def raw_ternary_pass(forbidden, t):
    """Physical word-basis pass matrix and a substochastic comparison kernel."""
    size = 8
    # The failing vector is dual to the seven tilted passing words.
    amplitudes = [(1+t)**(3-h)*(t-1)**h
                  for h in ((x ^ forbidden).bit_count() for x in range(size))]
    norm = (2*(1+t*t))**3
    assert sum(a*a for a in amplitudes) == norm
    matrix = [[int(x == y)-amplitudes[y]*amplitudes[x]/norm for x in range(size)]
              for y in range(size)]
    # Orthogonality to each tilted passing column also checks the physical signs.
    for word in range(size):
        overlap = sum(amplitudes[y]*(1+t)**(3-h)*(1-t)**h
                      for y in range(size) for h in [(y ^ word).bit_count()])
        assert (overlap != 0) == (word == forbidden)
    distance_bound = 1-t**3
    weights = [size*distance_bound if x == forbidden and t != 1 else Q(1)
               for x in range(size)]
    row_ratios = [sum(abs(matrix[y][x])*weights[y] for y in range(size))/weights[x]
                  for x in range(size)]
    gamma = max(Q(1), max(row_ratios))
    assert gamma <= 1+size*(size+1)*distance_bound**2
    kernel = [[abs(matrix[y][x])*weights[y]/(gamma*weights[x]) for x in range(size)]
              for y in range(size)]
    for x in range(size):
        assert sum(kernel[y][x] for y in range(size)) <= 1
        assert all(matrix[y][x]**2 == gamma**2*kernel[y][x]*kernel[x][y]
                   for y in range(size))
    adjacent = [forbidden ^ (1 << i) for i in range(3)]
    g_squared = amplitudes[adjacent[0]]**2/norm
    assert all(sum(abs(matrix[y][x]) for y in adjacent) == 1+g_squared for x in adjacent)
    return matrix, kernel, gamma


def late_word_domination():
    size = 16
    clauses = [((0, 1, 2), 0), ((1, 2, 3), 5), ((0, 2, 3), 3), ((0, 1, 3), 6)]

    def local_word(word, sites):
        return sum(((word >> site) & 1) << i for i, site in enumerate(sites))

    solutions = [x for x in range(size) if all(local_word(x, s) != f for s, f in clauses)]
    point_checks = event_checks = 0
    for tilts in [(Q(3, 4), Q(9, 10), Q(1), Q(7, 8)),
                  (Q(1), Q(2, 3), Q(3, 4), Q(1))]:
        for input_kind in ("flat", "biased", "entangled"):
            # The two entries label an untouched workspace. Tracing it out allows mixed inputs.
            state = []
            for x in range(size):
                amplitude = Q(1, 4) if input_kind == "flat" else Q(3, 5)**(4-x.bit_count())*Q(4, 5)**x.bit_count()
                amplitude *= (-1)**((x & 5) == 5)*sign(x, 2)
                state.append((Q(0), amplitude) if input_kind == "entangled" and x & 1
                             else (amplitude, Q(0)))
            law = [sum(a*a for a in pair) for pair in state]
            assert sum(law) == 1
            price = Q(1)
            for (sites, forbidden), t in zip(clauses, tilts):
                matrix, kernel, gamma = raw_ternary_pass(forbidden, t)
                support = sum(1 << i for i in sites)
                new_state = [[Q(0), Q(0)] for _ in range(size)]
                new_law = [Q(0)]*size
                for x, y in product(range(size), repeat=2):
                    if (x ^ y) & ~support:
                        continue
                    i, j = local_word(x, sites), local_word(y, sites)
                    for work in range(2):
                        new_state[y][work] += matrix[j][i]*state[x][work]
                    new_law[y] += kernel[j][i]*law[x]
                assert sum(new_law) <= sum(law)
                price *= gamma*gamma
                state, law = new_state, new_law
                masses = [sum(a*a for a in pair) for pair in state]
                for y in range(size):
                    assert masses[y] <= price*law[y]
                    point_checks += 1
            quantum_verified = sum(masses[y] for y in solutions)
            classical_verified = sum(law[y] for y in solutions)
            assert 0 < quantum_verified <= price*classical_verified
            assert 0 < sum(law) < 1 and quantum_verified < 1
            event_checks += 1
    return point_checks, event_checks


if __name__ == "__main__":
    points, corrected = parity_checks()
    colors = equality_clicks()
    transitions = dephased_transitions()
    path_observables = trajectory_controls()
    graphs, edges = brooks_controls()
    dominated_words, verified_events = late_word_domination()
    print(f"Verified {points} all-pass endpoint bounds and {corrected} full corrected outcome trees.")
    print(f"Verified {colors} tilted edge-click probabilities and proper colorings on "
          f"{graphs} cubic graphs with {edges} edges.")
    print(f"Verified {transitions} finite-tilt dephased corrections against the ideal syndrome update.")
    print(f"Verified {path_observables} signed endpoint observables by paired trajectory laws.")
    print(f"Verified {dominated_words} pointwise mass bounds and {verified_events} final nonlinear "
          "SAT verification probabilities under substochastic word sampling.")
