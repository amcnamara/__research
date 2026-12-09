"""Named Hall cliques and their original SAT words from positive cross-edge inputs."""

from dataclasses import dataclass
from itertools import combinations

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from check_shared_negations_on_matching_products import dual_rails
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from kleene_matching_on_partial_permissions import augmenting_matcher


@dataclass
class HallProgram:
    circuit: GateList
    vertices: tuple
    levels: int
    cutoff: int
    small_shore: int


def meet(c, left, right):
    return c.both(left[0], right[0]), c.either(left[1], right[1])


def join(c, left, right):
    return c.either(left[0], right[0]), c.both(left[1], right[1])


def any_pair(c, pairs):
    out = c.zero, c.one
    for pair in pairs:
        out = join(c, out, pair)
    return out


def before(c, levels):
    """Wire at j is the union of exact flags with index below j."""
    result = [c.zero]
    for flag in levels:
        result.append(c.either(result[-1], flag))
    return result


def cover_clique(c, n, permissions, omissions, *, matched=None):
    """König cover in the graph of missing edges, then first n+1 independent vertices."""
    if matched is None:
        ordinary, edges = augmenting_matcher(n, return_witness=True)
        compiled = dual_rails(c, ordinary, omissions, permissions)
        matched = [compiled[w] for w in edges]
    left = [any_pair(c, matched[i*n:(i+1)*n])[::-1] for i in range(n)]
    for _ in range(n):
        right = [any_pair(c, (meet(c, left[i], (omissions[i*n+j], permissions[i*n+j]))
                              for i in range(n))) for j in range(n)]
        left = [join(c, left[i], any_pair(c, (meet(c, right[j], matched[i*n+j])
                                              for j in range(n)))) for i in range(n)]
    eligible = left + [pair[::-1] for pair in right]
    # The last right update already explored all simple alternating paths to a column.
    limit = n+1
    thresholds = [(c.one, c.zero)] + [(c.zero, c.one)]*limit
    first = []
    for candidate in eligible:
        first.append(meet(c, candidate, thresholds[limit][::-1]))
        for k in range(limit, 0, -1):
            thresholds[k] = join(c, thresholds[k], meet(c, candidate, thresholds[k-1]))
    return tuple(meet(c, x, thresholds[limit]) for x in first)


def unique_sparse_cliques(c, n):
    """All candidates of weight at most 2n−2. At most one is legal on this sparse band."""
    words = []
    for p in sorted({1, 2, n-1, n}):
        q = n+1-p
        if min(p, q) < 1 or p*q > 2*n-2:
            continue
        for aa in combinations(range(n), p):
            for bb in combinations(range(n), q):
                yes = c.fold(8, (n*i+j for i in aa for j in bb), 1)
                vertices = frozenset((*aa, *(n+j for j in bb)))
                words.append((yes, vertices))
    return tuple((c.fold(14, (w for w, chosen in words if v in chosen), 0),
                  c.fold(14, (w for w, chosen in words if v not in chosen), 0)) for v in range(2*n))


def sparse_price(n, a):
    cutoff = (a+1)*(n-a)-1
    excess_limit = 2*a*cutoff//n
    return 1+excess_limit+n*n-cutoff, cutoff, excess_limit


def heavy_records(c, n, a):
    sites = [tuple(i*n+j for j in range(n)) for i in range(n)]
    sites.extend(tuple(i*n+j for i in range(n)) for j in range(n))
    local = [sorted_counts(c, ids) for ids in sites]
    threshold = n-a
    tails = [event for events, _ in local for event in events[threshold+1:n+1]]
    sums, ordering = sorted_counts(c, tails)
    return local, sums, ordering


def heavy_rails(c, n, a, local, ordering, sparse_levels):
    threshold = n-a
    earlier = before(c, sparse_levels)
    total = 2*n*a
    # The sparse decoder certifies that the other sorted positions are all zero.
    tail_no = invert_sort(c, ordering, [earlier[min(j, len(sparse_levels))] for j in range(1, total+1)])
    heavy = []
    absent = []
    for v, (events, tape) in enumerate(local):
        signs = tail_no[a*v:a*(v+1)]
        heavy.append((events[threshold+1], signs[0]))
        absent.append(invert_sort(c, tape, [c.zero]*threshold + signs))
    yes, no = [], []
    for i in range(n):
        for j in range(n):
            x = n*i+j
            yes.append(c.both(x, c.either(heavy[i][0], heavy[n+j][0])))
            no.append(c.both(c.either(heavy[i][1], absent[i][j]),
                             c.either(heavy[n+j][1], absent[n+j][i])))
    return yes, no


def hall_clique(n, *, small_shore=None):
    """Zero means the unique sparse band; a positive override selects heavy-vertex recovery."""
    if n < 1:
        raise ValueError('expected positive shore size')
    c = GateList(n*n)
    if n == 1:
        return HallProgram(c, ((0,c.zero), (0,c.zero)), 1, 1, 0)
    unique_levels = (n-1)**2+2
    if small_shore is None:
        choices = [(unique_levels, 0), *((sparse_price(n, a)[0], a) for a in range(1, n//2+1))]
        _, small_shore = min(choices)
    if not 0 <= small_shore <= n//2:
        raise ValueError('small shore exceeds half the host')
    raw = list(range(n*n))
    weights, tape = sorted_counts(c, raw)
    if small_shore:
        levels, cutoff, cap = sparse_price(n, small_shore)
        local, sums, ordering = heavy_records(c, n, small_shore)
    else:
        levels, cutoff, cap = unique_levels, 2*n-2, 0
    dense = weights[cutoff+1]
    sparse_thresholds = [c.either(dense, sums[k]) for k in range(1, cap+1)] if small_shore else []
    thresholds = [c.one, *sparse_thresholds, *weights[cutoff+1:n*n+1]]
    assert len(thresholds) == levels
    flags = layer_flags(c, thresholds, list(range(levels)))
    sparse = c.fold(14, flags[:cap+1], 0)
    dense_weights = flags[cap+1:]
    dense_no = invert_sort(c, tape, [c.zero]*(cutoff+1) + before(c, dense_weights)[1:-1])
    if small_shore:
        low_yes, low_no = heavy_rails(c, n, small_shore, local, ordering, flags[:cap+1])
        edges = [c.either(c.both(dense, y), c.both(sparse, z)) for y,z in zip(raw, low_yes, strict=True)]
        absent = [c.either(c.both(dense, y), c.both(sparse, z)) for y,z in zip(dense_no, low_no, strict=True)]
        vertices = cover_clique(c, n, edges, absent)
    else:
        high = cover_clique(c, n, raw, dense_no)
        low = unique_sparse_cliques(c, n)
        vertices = tuple(tuple(c.either(c.both(dense, h), c.both(sparse, l))
                               for h,l in zip(hp, lp, strict=True)) for hp,lp in zip(high, low, strict=True))
    return HallProgram(c, vertices, levels, cutoff, small_shore)


def native_wires(program, host):
    """Emit the original successful completion using the two reported vertex rails."""
    c = program.circuit
    active = len(program.vertices)
    if host.network.vertices not in (active+1, active+2) or host.network.target != active//2+1:
        raise ValueError('host must have one or two isolates and the Hall clique target')
    zero = c.zero, c.one
    raw = [zero, *program.vertices, *([zero]*(host.network.vertices-len(program.vertices)))]
    for a, b, compare in host.network.gates:
        left, right = raw[a], raw[b]
        together = meet(c, left, right)
        neither = meet(c, left[::-1], right[::-1])
        raw.extend((together, meet(c, left, right[::-1]), meet(c, left[::-1], right),
                    join(c, together, neither)))
        if compare:
            raw.append(join(c, left, right))
    values = [raw[tag] for tag in host.slot_labels]
    for row, inside in zip(host.port_rows, host.private, strict=True):
        assert len(values) == inside[0]
        ports = [values[abs(v)] if v > 0 else values[-v][::-1] for v in row]
        values.extend((ports[1], ports[2], ports[0]))
    return [c.zero, *(values[tag][0] for tag in host.fields), *([c.zero]*(3*len(host.permissions)))]
