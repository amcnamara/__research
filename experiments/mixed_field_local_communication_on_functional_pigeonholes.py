"""Finite checks of local support, matching projections, and field transfers."""

from itertools import combinations, product


def closure(neighbors, touched, s, rooted):
    seen_holes = set().union(*(neighbors[u] for u, _ in touched))
    roots = {u for u, row in enumerate(neighbors) if row & seen_holes}
    answer = set()
    for k in range(1, s + 1):
        for subset in combinations(range(len(neighbors)), k):
            if rooted:
                reached = {subset[0]}
                while True:
                    grow = {v for v in subset if any(neighbors[v] & neighbors[u] for u in reached)}
                    if reached == grow:
                        break
                    reached = grow
                if len(reached) < k or not roots.intersection(subset):
                    continue
            boundary = {v for v in set.union(*neighbors)
                        if sum(v in neighbors[u] for u in subset) == 1}
            assert boundary  # expansion on all the small subsets in this control
            if boundary <= seen_holes:
                answer.update(subset)
    return answer


def extends_matching(neighbors, pigeons, touched, mask):
    chosen = [(u, v) for i, (u, v) in enumerate(touched) if mask >> i & 1]
    left, right = {u for u, _ in chosen}, {v for _, v in chosen}
    if len(chosen) != len(left) or len(chosen) != len(right):
        return False
    forbidden = {e for i, e in enumerate(touched) if not mask >> i & 1}
    owner = {}

    def augment(u, seen):
        for v in neighbors[u] - right - seen:
            if (u, v) in forbidden:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = u
                return True
        return False
    return all(augment(u, set()) for u in sorted(pigeons - left))


def coefficients(values, prime):
    """Boolean-cube Möbius transform, independent of monomial order."""
    coeff = list(values)
    for k in range((len(values)-1).bit_length()):
        for i in range(len(values)):
            if (i >> k) & 1:
                coeff[i] = (coeff[i] - coeff[i ^ (1 << k)]) % prime
    return coeff


def residue(vector, base, p):
    v = vector.copy()
    for i, b in sorted(base.items()):
        if v[i]:
            a = v[i]
            v = [(x-a*y) % p for x, y in zip(v, b)]
    return v


def local_transfer(domain, width):
    size = 1 << width
    checks = 0
    for p in (2, 3, 5, 7):
        basis = {}
        for missing in sorted(set(range(size)) - domain):
            values = [int(i == missing) for i in range(size)]
            v = residue(coefficients(values, p), basis, p)
            pivot = next(i for i, a in enumerate(v) if a)
            basis[pivot] = [(a * pow(v[pivot], -1, p)) % p for a in v]
        for predicate in range(1 << size):
            values = [(1 + i % (p-1)) * ((predicate >> i) & 1) for i in range(size)]
            vanishes = not any(values[i] for i in domain)
            assert vanishes == (not any(residue(coefficients(values, p), basis, p)))
            checks += 1
    return checks


def projected_domains(neighbors, unsat):
    edges = tuple((u, v) for u, ns in enumerate(neighbors) for v in sorted(ns))
    partial = []
    for assignment in product(*[[-1, *sorted(ns)] for ns in neighbors]):
        used = [v for v in assignment if v >= 0]
        if len(used) == len(set(used)):
            partial.append({(u, v) for u, v in enumerate(assignment) if v >= 0})
    assert unsat == (not any(len(x) == len(neighbors) for x in partial))
    domains, projections, interfaces = set(), 0, 0
    for width in (1, 2, 3):
        for touched in combinations(edges, width):
            C = closure(neighbors, touched, 2, False)
            assert C == closure(neighbors, touched, 2, True)
            domain = {sum(1 << i for i, e in enumerate(touched) if e in match)
                      for match in partial if C <= {u for u, _ in match}}
            for mask in range(1 << width):
                assert extends_matching(neighbors, C, touched, mask) == (mask in domain)
                projections += 1
            if domain:
                domains.add((width, frozenset(domain)))
            interfaces += 1
    return domains, projections, interfaces


def main():
    domains, projections, interfaces = projected_domains(
        [{0, 1}, {1, 2}, {2, 3}, {3, 0}, {0, 2}], True)
    more, marked, ports = projected_domains(
        [{0, 1}, {1, 2}, {2, 3}, {3, 0}, {0, 2, 4}], False)
    domains |= more
    projections += marked
    interfaces += ports
    assert any(w == 3 and 1 < len(d) < 8 for w, d in domains)
    checks = sum(local_transfer(d, w) for w, d in domains)
    print(f"{interfaces} closures, {projections} pinned matching projections,"
          f" {checks} local ideal tests over characteristics 2, 3, 5 and 7.")


if __name__ == "__main__":
    main()
