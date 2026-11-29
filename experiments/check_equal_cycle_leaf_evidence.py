"""Finite graph and literal-weight controls for equal-length negative cycles.

The graph fixtures exercise the surgery and the native Ising identity. They do
not test convergence of the conditional terminal laws in the hardness theorem.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_native_sampling_after_summing_private_leaves import full_atom
from evidence_on_private_leaf_bonds import ObservedLeafLaw


def neighbors(size, edges):
    graph = [set() for _ in range(size)]
    for u, v in edges:
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def distances(graph, start, omit=None):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in dist and (u, v) != omit:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def girth(graph):
    return min(d + 1 for u, ends in enumerate(graph) for v in ends if u < v
               if (d := distances(graph, u, (u, v)).get(v)) is not None)


def bipartite(graph):
    dist = distances(graph, 0)
    assert len(dist) == len(graph)
    return all(dist[u] % 2 != dist[v] % 2
               for u, ends in enumerate(graph) for v in ends)


def base_controls(n, chords, spacing):
    ring = [(u, (u+1) % n) for u in range(n)]
    graph = neighbors(n, ring + chords)
    assert all(len(ends) == 3 for ends in graph)
    # Keep this chord with same-parity endpoints as a specified odd-cycle witness.
    u, v = chords[0]
    assert (v-u) % 2 == 0
    dist = [distances(graph, u) for u in range(n)]
    admissible = []
    for triple in combinations(chords[1:], 3):
        separation = min(dist[a][b] for e, f in combinations(triple, 2)
                         for a in e for b in f)
        if separation >= spacing:
            admissible.append(triple)
    # Three iid directed edge choices: six orders and two orientations per edge.
    probability = Fraction(len(admissible) * 6 * 8, (3*n)**3)
    assert probability > 0
    return ring, admissible[-1], len(admissible), probability, girth(graph)


def lifted_copy(ring, chords, cut):
    n = len(ring)
    colors = [[], [], []]
    colored = [(u, v, i % 2) for i, (u, v) in enumerate(ring)]
    colored.extend((u, v, 2) for u, v in chords if (u, v) not in cut)
    for u, v, color in colored:
        colors[color].extend((2*u+s, 2*v+1-s) for s in (0, 1))
    ports = [2*u+s for edge in cut for u in edge for s in (0, 1)]
    graph = neighbors(2*n, sum(colors, []))
    assert bipartite(graph)
    assert {u for u, ends in enumerate(graph) if len(ends) == 2} == set(ports)
    separation = min((distances(graph, u)[v] for u, v in combinations(ports, 2)),
                     default=None)
    return colors, separation


def join_controls(n, colors, cut, copy_spacing, host, base_girth):
    copies = max(max(edge) for edge in host) + 1
    host_graph = neighbors(copies, host)
    assert all(len(ends) == 3 for ends in host_graph)
    joined = [[(2*n*i+u, 2*n*i+v) for i in range(copies) for u, v in edges]
              for edges in colors]
    for i, j in host:
        left = cut[sorted(host_graph[i]).index(j)]
        right = cut[sorted(host_graph[j]).index(i)]
        for s in (0, 1):
            for u, v in zip(left, right if s == 0 else right[::-1]):
                joined[2].append((2*n*i+2*u+s, 2*n*j+2*v+s))
    graph = factor_controls(joined, n)
    assert bipartite(graph) == bipartite(host_graph)
    # A cycle leaving a copy needs at least two joins, with an internal path
    # between distinct exposed vertices after each crossing.
    actual = girth(graph)
    assert actual >= min(base_girth, 2*(copy_spacing+1))
    return joined, actual


def factor_controls(colors, n):
    size = 2*len(colors[2])
    for color in colors:
        assert Counter(v for e in color for v in e) == dict.fromkeys(range(size), 1)
    negative = neighbors(size, colors[0] + colors[1])
    unseen = set(range(size))
    lengths = []
    while unseen:
        cycle = distances(negative, min(unseen))
        unseen.difference_update(cycle)
        assert all(len(negative[u]) == 2 for u in cycle)
        lengths.append(len(cycle))
    assert lengths == [n] * (size//n)
    return neighbors(size, sum(colors, []))


def native_law(colors, decorated):
    edges = sum(colors, [])
    sites = 2*len(colors[2])
    rows = [(sign*(u+1), sign*(v+1), sites+1+i)
            for i, (u, v) in enumerate(edges)
            for sign in [1 if i >= len(edges)-len(colors[2]) else -1]]
    pins = {leaf: 0 for _, _, leaf in rows}
    return ObservedLeafLaw(rows, decorated, pins)


def native_controls(colors, seed):
    edges = sum(colors, [])
    sites = 2*len(colors[2])
    rng = Random(seed)
    draws = atoms = physical_rows = 0
    for decorated in (False, True):
        law = native_law(colors, decorated)
        h0, h1, h2 = law.h[:3]
        scale = (1 << (len(edges)+1)) * h0**len(colors[2]) * h2**sites
        assert scale == law.weight(dict.fromkeys(law.ports, 0))
        lambda2, b2 = h0*h2/h1**2, h0/h2
        masks = list(range(1 << sites)) if sites == 8 else [
            0, (1 << sites)-1, sum(1 << i for i in range(0, sites, 2)),
            rng.getrandbits(sites)]
        for mask in masks:
            word = {v: (mask >> (v-1)) & 1 for v in law.ports}
            unequal = sum(word[u+1] != word[v+1] for u, v in edges)
            # Positive masses allow squared ratios to avoid square roots.
            assert (law.weight(word)/scale)**2 == b2**mask.bit_count()/lambda2**unequal
            atoms += 1
        full_atom(law, law.restore(word, rng))
        physical_rows += len(edges)*(25 if decorated else 19)
        draws += 1
    return atoms, draws, physical_rows


def splice(left, right, left_edge, right_edge):
    """Match the first end on either side to the second at the other."""
    for colors, (u, v) in ((left, left_edge), (right, right_edge)):
        graph = neighbors(2*len(colors[2]), sum(colors, []))
        assert v in distances(graph, u, (u, v))  # The removed bond is not a bridge.
    offset = 2*len(left[2])
    joined = [ends + [(offset+u, offset+v) for u, v in other]
              for ends, other in zip(left, right)]
    a, b = left_edge
    c, d = (offset+v for v in right_edge)
    joined[2].remove((a, b))
    joined[2].remove((c, d))
    seams = [(a, d), (b, c)]
    joined[2].extend(seams)
    return joined, seams


def switch_weights(hard, filler, joined, left_edge, right_edge):
    rng = Random(472)
    endpoint_tests = word_tests = marginal_tests = 0
    for decorated in (False, True):
        old, extra, new = (native_law(colors, decorated) for colors in
                           (hard, filler, joined))
        h = old.h
        assert h[0] < h[1] < h[2]
        bottom = (h[0]/h[2])**2

        def ratio(a, b, c, d):
            return h[a+d]*h[b+c]/(h[a+b]*h[c+d])

        for c, d in product((0, 1), repeat=2):
            ratios = [ratio(a, b, c, d) for a, b in product((0, 1), repeat=2)]
            assert bottom <= min(ratios) <= max(ratios) <= 1/bottom
            # Conditional on this entire filler word the replaced normalizer is
            # an average of these four ratios under the original hard marginal.
            assert min(ratios)/max(ratios) >= bottom**2
            endpoint_tests += len(ratios)
        kappa = h[0]*h[2]/h[1]**2
        assert 0 < kappa < 1
        bits = tuple(product((0, 1), repeat=2))
        for mass in product(range(5), repeat=4):
            if sum(mass) != 4:
                continue
            tilt = []
            for i, (a, b) in enumerate(bits):
                direct = sum(Fraction(n, 4)*ratio(a, b, c, d)
                             for n, (c, d) in zip(mass, bits))
                exceptional = 1/kappa if a == b else kappa
                assert direct == 1 + (exceptional-1)*Fraction(mass[3-i], 4)
                tilt.append(direct)
            assert min(tilt) >= kappa*max(tilt)
            marginal_tests += 1
        # A deterministic filler with both bits one gives hard-00 multiplier
        # 1/kappa. Assign old hard mass kappa/(1+kappa) to that endpoint.
        share = kappa/(1+kappa)
        mean = share/kappa + 1-share
        moment = (share/kappa**2+1-share)/mean**2
        assert moment == (1+kappa)**2/(4*kappa)
        for _ in range(3):
            x = {v: rng.randrange(2) for v in old.ports}
            y = {v: rng.randrange(2) for v in extra.ports}
            merged = x | {len(x)+v: bit for v, bit in y.items()}
            args = [x[v+1] for v in left_edge] + [y[v+1] for v in right_edge]
            # Two separate printers sum two anchors. The combined one sums one.
            assert 2*new.weight(merged) == old.weight(x)*extra.weight(y)*ratio(*args)
            word_tests += 1
    return endpoint_tests, word_tests, marginal_tests


def padding_controls(ring, chords, hard, hard_girth, counts):
    n = len(ring)
    unit, _ = lifted_copy(ring, chords, ())
    unit_girth = girth(factor_controls(unit, n))
    hard_size = 2*len(hard[2])
    hard_joins = {e for e in hard[2] if e[0]//(2*n) != e[1]//(2*n)}
    hard_edge = min(hard_joins)
    odd_chord, spare, exit_chord = chords[:3]
    inlet = (2*spare[0], 2*spare[1]+1)
    outlet = (2*exit_chord[0], 2*exit_chord[1]+1)
    filler = unit
    for count in range(1, max(counts)+1):
        if count > 1:
            last_outlet = tuple((count-2)*2*n+v for v in outlet)
            filler, links = splice(filler, unit, last_outlet, inlet)
            assert all((u-v) % 2 for u, v in links)
        if count not in counts:
            continue
        assert bipartite(factor_controls(filler, n))
        joined, seams = splice(hard, filler, hard_edge, inlet)
        graph = factor_controls(joined, n)
        assert not bipartite(graph)
        actual = girth(graph)
        assert actual >= min(hard_girth, unit_girth)
        u, v = odd_chord
        for offset in range(0, len(graph), 2*n):
            assert all((offset+2*u+s, offset+2*v+1-s) in joined[2] for s in (0, 1))
        # The public sheet phase at site v is v % 2. Erase the original hard
        # macro joins still present and the two crossings into the filler chain.
        deleted = (hard_joins - {hard_edge}) | set(seams)
        edges = [e for e in sum(joined, []) if e not in deleted]
        assert all((u-v) % 2 for u, v in edges)
        assert len(deleted) <= len(hard_joins)+2
        # Numeric order keeps each 2n-site copy contiguous. Only the previous
        # and next filler links can cross beside the current copy's <=3n edges.
        changes = [0]*len(graph)
        for u, v in edges:
            changes[min(u, v)] += 1
            changes[max(u, v)] -= 1
        opened = width = 0
        for change in changes:
            opened += change
            width = max(width, opened)
        assert opened == 0 and width <= 3*n+4
        bad = sum((u-v) % 2 == 0 for u, v in sum(joined, []))
        assert len(graph) == hard_size + 2*n*count
        print("filler count, joined size, girth, sheet defects, deleted edges, cutwidth",
              count, len(graph), actual, bad, len(deleted), width, flush=True)
        if n == 8 and count == 2:
            print("seam endpoint weights, full core weight products, filler marginals",
                  switch_weights(hard, filler, joined, hard_edge, inlet), flush=True)


def main():
    partners = (40,57,34,53,61,16,36,41,20,50,62,27,45,32,54,24,
                44,63,28,46,31,38,51,35,59,52,48,56,49,55,60,58)
    remaining = set(range(64))
    large = []
    for v in partners:
        u = min(remaining)
        remaining.remove(u)
        remaining.remove(v)
        large.append((u, v))
    small = [(u, u+4) for u in range(4)]
    hosts = (list(combinations(range(4), 2)), list(product(range(3), range(3, 6))))
    for n, chords, spacing in ((8, small, 1), (64, large, 5)):
        ring, cut, choices, probability, base_girth = base_controls(n, chords, spacing)
        colors, lift_spacing = lifted_copy(ring, chords, cut)
        assert lift_spacing >= min(spacing, base_girth-1)
        print("base, girth, candidate triples, iid probability, minimum terminal distance",
              n, base_girth, choices, probability, lift_spacing, flush=True)
        for host in hosts:
            joined, actual = join_controls(n, colors, cut, lift_spacing, host, base_girth)
            print("joined size, common negative cycle length, girth", 2*len(joined[2]),
                  n, actual, flush=True)
            if n == 8:
                print("joined core atoms, literal full words, printed rows",
                      native_controls(joined, len(host)), flush=True)
            if host == hosts[0]:
                padding_controls(ring, chords, joined, actual, (1, 2, 16) if n == 8 else (1, 4))
        if n == 8:
            native = [ring[::2], ring[1::2], chords]
            print("exhaustive base atoms, literal full words, printed rows",
                  native_controls(native, 8), flush=True)


if __name__ == "__main__":
    main()
