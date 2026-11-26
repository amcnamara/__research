"""Two-port stabilizer measurement, singular boundary relations and three-plane completion."""

from itertools import combinations, product
from random import Random

from balanced_three_readouts import bits, xor, make_graph
from balanced_three_solver import normal_witness
from quadratic_pair_dichotomy import rank
from singer_sat_interfaces import kernel, invert, linear


def parity(value):
    return value.bit_count() % 2


def evaluate(forms, word):
    return sum(parity(f & word) << j for j, f in enumerate(forms))


def graph_chart(graph, sites, checks):
    """Restrict global graph words to checks, then graphify a Lagrangian projection.

    Returns the reduced graph and original binary words corresponding to its unit
    first coordinates. Invisible directions become additional isolated sites.
    """
    ambient = kernel(checks, len(graph))

    def restrict(form):
        return sum(parity(form & w) << j for j, w in enumerate(ambient))

    first, second = [[restrict(f) for f in seq] for seq in
                     ([1 << i for i in sites], [graph[i] for i in sites])]
    independent = []
    swapped = []
    for j, f in enumerate(first):
        if rank(independent + [f]) > len(independent):
            independent.append(f)
        else:
            swapped.append(j)
    for j in swapped:
        first[j], second[j] = second[j], first[j]
    assert rank(first) == len(first)
    for i in range(len(graph)):
        f = restrict(1 << i)
        if rank(first + [f]) > len(first):
            first.append(f)
            second.append(0)
    assert len(first) == len(ambient)
    # Column j is the selected first-coordinate image of ambient basis vector j.
    inverse = invert([evaluate(first, 1 << j) for j in range(len(ambient))])
    lift = [linear(ambient, w) for w in inverse]
    reduced = [sum(parity(f & w) << j for j, w in enumerate(inverse))
               for f in second]
    for i, row in enumerate(reduced):
        reduced[i] = row & ~(1 << i)
    assert all((row >> j & 1) == (reduced[j] >> i & 1)
               for i, row in enumerate(reduced) for j in range(i))
    return reduced, lift


def compatible(graph, words, sites):
    fields = [evaluate(graph, w) for w in words]
    return all(rank([sum(((v >> i) & 1) << j for j, v in enumerate(words)),
                     sum(((v >> i) & 1) << j for j, v in enumerate(fields))]) <= 1
               for i in sites)


def small_image(graph, lift, forms):
    """Find compatible reduced words giving independent evaluations of up to two forms."""
    tags = [evaluate(forms, w) for w in lift]
    if not forms:
        return []
    if len(forms) == 1:
        return next(([w] for w, t in zip(lift, tags) if t), None)
    assert len(forms) == 2
    labels = [3 * (t & 1) + 4 * ((t >> 1) & 1) for t in tags]
    colors = normal_witness(graph, labels)
    if colors is None:
        return None
    result = [xor(w for w, c in zip(lift, colors) if c >> j & 1) for j in range(2)]
    assert rank([evaluate(forms, w) for w in result]) == 2
    return result


def boundary_witness(graph, ports, target):
    """target is a basis in coordinates (x on ports, y on ports), all bit-packed."""
    r = len(ports)
    assert len(target) == rank(target) == r <= 2
    port_forms = [1 << i for i in ports] + [graph[i] for i in ports]
    checks = [linear(port_forms, m) for m in kernel(target, 2*r)]
    sites = [i for i in range(len(graph)) if i not in ports]
    reduced, lift = graph_chart(graph, sites, checks)
    outputs, selected = [], []
    for j, f in enumerate(port_forms):
        component = sum(((t >> j) & 1) << i for i, t in enumerate(target))
        if rank(selected + [component]) > len(selected):
            selected.append(component)
            outputs.append(f)
    answer = small_image(reduced, lift, outputs)
    if answer is not None:
        assert compatible(graph, answer, sites)
        assert rank([evaluate(port_forms, w) for w in answer] + list(target)) == r
    return answer


def extend(graph, readouts, seeds):
    """Extend a jointly compatible seed whose remaining output codimension is at most two."""
    sites = list(range(len(graph)))
    assert compatible(graph, seeds, sites)
    annihilator = kernel([evaluate(readouts, w) for w in seeds], len(readouts))
    assert len(annihilator) <= 2
    forms = [linear(readouts, a) for a in annihilator]
    checks, free = [], []
    for i in sites:
        line = next(((w >> i & 1, parity(graph[i] & w)) for w in seeds
                     if (w >> i & 1) or parity(graph[i] & w)), None)
        if line is None:
            free.append(i)
        else:
            x, y = line
            checks.append((graph[i] if x else 0) ^ ((1 << i) if y else 0))
    reduced, lift = graph_chart(graph, free, checks)
    completion = small_image(reduced, lift, forms)
    if completion is None:
        return None
    result = list(seeds) + completion
    assert compatible(graph, result, sites)
    assert rank([evaluate(readouts, w) for w in result]) == len(readouts)
    return result


def subspace(basis):
    return frozenset(linear(basis, v) for v in range(1 << len(basis)))


def lagrangians(r):
    answer = {}
    mask = (1 << r) - 1
    for basis in combinations(range(1, 1 << (2*r)), r):
        if rank(basis) == r and all(not parity(((x & mask) & (y >> r)) ^
                                              ((y & mask) & (x >> r)))
                                    for x,y in combinations(basis, 2)):
            answer[subspace(basis)] = basis
    return answer


def brute_boundary(graph, ports):
    helpers = [i for i in range(len(graph)) if i not in ports]
    port_forms = [1 << i for i in ports] + [graph[i] for i in ports]
    reachable = set()
    for directions in product(range(3), repeat=len(helpers)):
        rows = [(1 << i, graph[i], graph[i] ^ (1 << i))[d]
                for i,d in zip(helpers, directions)]
        images = [evaluate(port_forms, w) for w in kernel(rows, len(graph))]
        reachable.add(subspace(images))
    return reachable


def brute_extend(graph, forms, seed):
    candidates = [w for w in range(1, 1 << len(graph))
                  if compatible(graph, [seed,w], range(len(graph)))]
    return any(rank([evaluate(forms,w) for w in (seed,u,v)]) == 3 and
               compatible(graph, [u,v], range(len(graph))) for u,v in combinations(candidates,2))


if __name__ == '__main__':
    rng = Random(81931)
    comparisons = reachable = singular = seed_cases = seed_yes = 0
    for n in range(2, 9):
        for _ in range(22):
            graph = make_graph(n, [e for e in combinations(range(n),2) if rng.randrange(2)])
            for r in (1, 2):
                ports = list(range(r))
                direct = brute_boundary(graph, ports)
                for space, basis in lagrangians(r).items():
                    result = boundary_witness(graph, ports, basis)
                    assert (result is not None) == (space in direct)
                    comparisons += 1
                    reachable += bool(result)
                    singular += bool(result) and rank([b & ((1 << r)-1) for b in basis]) < r
            if n >= 3:
                forms = [1,2,4]
                for _ in range(3):
                    seed = rng.randrange(1 << n) | (1 << rng.randrange(3))
                    truth = brute_extend(graph, forms, seed)
                    assert (extend(graph, forms, [seed]) is not None) == truth
                    seed_cases += 1
                    seed_yes += truth
    print(comparisons, 'one/two-port Lagrangian targets,', reachable, 'reachable,',
          singular, 'with singular first-coordinate projection;', seed_cases,
          'three-plane seed extensions,', seed_yes, 'positive')
