"""Recover a witness from signed degree-list packets and predict the padded support bit."""

from collections import defaultdict
from itertools import combinations, product

from average_and_pointwise_projective_support import signed_padded_layouts
from cographic_local_normals import maximum_matching
from input_pivots_for_projective_witness_tensors import signed_quotient


class UnsupportedPackets(ValueError):
    """The signed packets lack the degree-factor certificate used here."""


def signed_degree_list(scope, forbidden):
    """Return local XOR conventions and the accepted Hamming weights."""
    size = len(scope)
    words = list(product((0, 1), repeat=size))
    options = []
    for flips in words:
        allowed, denied = set(), set()
        for word in words:
            weight = sum(x ^ y for x, y in zip(flips, word))
            (denied if word in forbidden else allowed).add(weight)
        if allowed and allowed.isdisjoint(denied):
            options.append((tuple(sorted(allowed)), flips))
    if not options:
        raise UnsupportedPackets("a packet is not a signed degree list")
    degrees, flips = min(options)
    return flips, degrees


def parity_environment(degrees, current):
    def one_parity(a, b):
        return len({i % 2 for i in degrees if a <= i <= b}) <= 1

    lower = min(i for i in degrees if one_parity(i, current))
    upper = max(i for i in degrees if one_parity(current, i))
    return lower, upper


def parity_minimum(edges, bounds):
    """Minimize total distance to parity intervals by one ordinary maximum matching."""
    graph = [[] for _ in range(2 * len(edges))]
    ports = [[] for _ in bounds]

    def link(a, b):
        graph[a].append(b)
        graph[b].append(a)

    for e, (a, b) in enumerate(edges):
        ports[a].append(2*e)
        ports[b].append(2*e+1)
        link(2*e, 2*e+1)
    for local, (lower, upper) in zip(ports, bounds):
        first = len(graph)
        count = len(local)-lower
        graph.extend([] for _ in range(count))
        for aux in range(first, first+count):
            for port in local:
                link(aux, port)
        optional_start = first+len(local)-upper
        for a, b in combinations(range(optional_start, first+count), 2):
            link(a, b)
    mates = maximum_matching(graph)
    return mates.count(-1), {e for e in range(len(edges)) if mates[2*e] == 2*e+1}


def degree_factor(edges, lists):
    """Return a feasible edge set or None for subcubic degree lists with gaps at most one."""
    degrees = [0] * len(lists)
    for a, b in edges:
        if a == b:
            raise ValueError("expected loopless edges")
        degrees[a] += 1
        degrees[b] += 1
    for d, allowed in zip(degrees, lists):
        if d > 3 or not allowed or min(allowed) < 0 or max(allowed) > d:
            raise ValueError("expected a nonempty subcubic degree list")
        if set(allowed) == {0, 3}:
            raise UnsupportedPackets("a cubic degree list has a gap of two")
    selected = set()
    while True:
        current = [0] * len(lists)
        for e in selected:
            for v in edges[e]:
                current[v] += 1
        cost = sum(min(abs(k-i) for i in allowed) for k, allowed in zip(current, lists))
        if not cost:
            return selected
        bounds = [parity_environment(allowed, k) for allowed, k in zip(lists, current)]

        def candidates():
            yield bounds
            for v, ((lower, upper), allowed) in enumerate(zip(bounds, lists)):
                for escape in (lower-1, upper+1):
                    if escape in allowed:
                        yield bounds[:v]+[(escape, escape)]+bounds[v+1:]

        for candidate in candidates():
            minimum, better = parity_minimum(edges, candidate)
            if minimum < cost:
                selected = better
                break
        else:
            return None


def packet_graph(packets):
    """Subdivide every shared name to reconcile local signs and keep the graph simple."""
    lists, ends = [], defaultdict(list)
    for scope, forbidden in packets.items():
        flips, degrees = signed_degree_list(scope, forbidden)
        packet = len(lists)
        lists.append(degrees)
        for v, flip in zip(scope, flips):
            ends[v].append((packet, flip))
    edges, readout = [], {}
    for v, uses in ends.items():
        if len(uses) > 2:
            raise UnsupportedPackets("a residual name has more than two packet incidences")
        middle = len(lists)
        first, flip = uses[0]
        readout[v] = len(edges), flip
        edges.append((first, middle))
        if len(uses) == 1:
            lists.append((0, 1))
        else:
            second, other_flip = uses[1]
            edges.append((second, middle))
            lists.append((0, 2) if flip == other_flip else (1,))
    return edges, lists, readout


def degree_core_word(rows, order):
    """Lift a factor to a satisfying assignment of every named core site."""
    rows, order = tuple(rows), tuple(order)
    mapping, packets = signed_quotient(rows, order, project_ternary=False)
    if packets is None:
        return None
    edges, lists, readout = packet_graph(packets)
    root_bits = {}
    gaps = [v for v, allowed in enumerate(lists) if allowed == (0, 3)]
    if gaps and all(set(allowed) <= {0, len(scope)} for scope, allowed in zip(packets, lists)):
        # All nontrivial original packets now impose signed equalities and pins.
        mapping, residual = signed_quotient(rows, order)
        if residual is None:
            return None
        assert not residual
    else:
        if len(gaps) > (len(lists)+1).bit_length()-1:
            raise UnsupportedPackets("too many mixed cubic gap-two choices")
        selected = None
        for choices in product((0, 3), repeat=len(gaps)):
            for v, degree in zip(gaps, choices):
                lists[v] = (degree,)
            selected = degree_factor(edges, lists)
            if selected is not None:
                break
        if selected is None:
            return None
        root_bits = {v: int(e in selected) ^ flip for v, (e, flip) in readout.items()}
    word = {v: root_bits.get(root, 0) ^ flip for v, (root, flip) in mapping.items()}
    assert all(any(word[abs(lit)] == int(lit > 0) for lit in row) for row in rows)
    return word


def padded_degree_word(rows, names):
    """Read a registered print and return a full verified word, None, or an unsupported error."""
    rows = tuple(rows)
    for order, core, exterior in signed_padded_layouts(rows, names):
        try:
            word = degree_core_word(core, order)
        except UnsupportedPackets:
            continue
        if word is None:
            return None
        word.update(exterior)
        assert all(any(word[abs(lit)] == int(lit > 0) for lit in row) for row in rows)
        return word
    raise UnsupportedPackets("no registered core split has a supported degree representation")


def predict_signed_degree_bit(rows, names):
    """Predict the ordinary projective support bit, using zero outside the recognized family."""
    try:
        return padded_degree_word(rows, names) is not None
    except ValueError:
        return False
