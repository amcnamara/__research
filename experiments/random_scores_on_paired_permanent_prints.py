"""Correct average numerical scores on registered cubic prints and recover integer permanents."""

from collections import Counter

from average_and_pointwise_projective_support import permanent_host, registered_moduli, registered_prime
from counting_witnesses_from_prime_field_scores import decoded_constant, integer_from_residues, padding_score
from pinned_gate_sign_cnf import zero_pad_rows
from signed_exact_cover_component_prints import mixed_print, panelize
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def curve_point(target, linear, quadratic, t, prime):
    """Normalize homogeneous pairs and return their product of scales in the actual field."""
    scale, head = 1, []
    for (a, b), (c, d), (e, f) in zip(target, linear, quadratic, strict=True):
        x = (a+t*(c+t*e)) % prime
        y = (b+t*(d+t*f)) % prime
        if x:
            head.append((1, y*pow(x, -1, prime) % prime))
            scale = scale*x % prime
        elif y:
            head.append((0, 1))
            scale = scale*y % prime
        else:
            return [], 0
    return head, scale


def corrected_core_value(target, prime, normalized_sample, rng):
    """One quadratic curve. The callback provides an independent exterior-normalized sample."""
    n = len(target)
    length = 32*(n+16)-1
    if n < 1 or prime <= length:
        raise ValueError("need a nonempty core and enough distinct nonzero field parameters")
    if any(not (a % prime or b % prime) for a, b in target):
        return 0
    linear = [(rng.randrange(prime), rng.randrange(prime)) for _ in target]
    quadratic = [(rng.randrange(prime), rng.randrange(prime)) for _ in target]
    samples = []
    for t in range(1, length+1):
        head, scale = curve_point(target, linear, quadratic, t, prime)
        value = scale*normalized_sample(head) % prime if scale else 0
        samples.append((t, value))
    return decoded_constant(samples, 2*n, prime)


def registered_sampler(core, sites, join, evaluate, rng):
    """Supply the evaluator with the original full formula and canonical activities at all sites."""
    total, prime = (sites+16)**3, registered_prime(sites)
    printed = ternary_padded_formula(core, sites, total, join)

    def normalized_sample(head):
        tail = [(1, x) if x < prime else (0, 1)
                for x in (rng.randrange(prime+1) for _ in range(total-sites))]
        outer = padding_score(prime, tail)
        if not outer:
            return 0
        return evaluate(prime, printed, head+tail)*pow(outer, -1, prime) % prime
    return normalized_sample


def doubled_host(side):
    """Double the row-column path graph and connect every degree-two vertex to its mirror."""
    if side < 2:
        raise ValueError("the one-by-one permanent needs no oracle")
    vertices, base = permanent_host(side)
    degree = Counter(v for edge in base for v in edge)
    assert set(degree.values()) <= {2, 3} and len(degree) == vertices
    edges = [*base, *((a+vertices, b+vertices) for a, b in base),
             *((v, v+vertices) for v in range(vertices) if degree[v] == 2)]
    return 2*vertices, edges, len(base)


def paired_panel_layout(vertices, edges):
    """Map every named site of the positive six-row print to its graph edge or fixed-zero guard."""
    ports = [[] for _ in range(vertices)]
    for v, (a, b) in enumerate(edges, 1):
        ports[a].append(v)
        ports[b].append(v)
    assert all(len(row) == 3 for row in ports)
    logical, private = panelize(ports)
    core, fields = mixed_print(logical)
    source_edge = {i+1: i for i in range(len(edges))}
    for inside, incident in zip(private, ports, strict=True):
        for j, name in enumerate(inside):
            source_edge[name] = incident[(j+1) % 3]-1
    representatives = {}
    for i, v in enumerate(fields, 1):
        if 0 < v <= len(edges):
            representatives.setdefault(v, i)
    return core, tuple(source_edge[v] if v else None for v in fields), tuple(
        representatives[i+1] for i in range(len(edges)))


def fixed_panel_core(side):
    """Return the fixed mixed physical print and named representatives for programmable edges."""
    vertices, edges, base_edges = doubled_host(side)
    core, sites, reps = paired_panel_layout(vertices, edges)
    return core, len(sites), (reps[:side**2], reps[base_edges:base_edges+side**2], reps[2*base_edges:])


def frozen_extension(core, sites, join, triples):
    """Append connected all-zero triples, preserving old words and a spare final join occurrence."""
    if triples < 0:
        raise ValueError("negative number of padding triples")
    rows = list(core)
    for _ in range(triples):
        a, b, c = range(sites+1, sites+4)
        rows.extend(zero_pad_rows((a, b, c)))
        rows.append((join, -a, b))
        sites += 3
        join = c
    return rows, sites, join


def matrix_target(matrix, sites, representatives):
    """Gate one host to the requested matrix, its mirror to the identity and all links off."""
    first, second, mirrors = representatives
    side = len(matrix)
    head = [(1, 1)]*sites
    for j, (a, b) in enumerate(zip(first, second, strict=True)):
        i, k = divmod(j, side)
        head[a-1] = (1, matrix[i][k])
        head[b-1] = (1, int(i == k))
    for v in mirrors:
        head[v-1] = (1, 0)
    return head


def permanent_from_random_scores(matrix, evaluate, rng):
    """Recover the integer zero-one permanent from a two-thirds random numerical evaluator."""
    side = len(matrix)
    if any(len(row) != side or any(v not in (0, 1) for v in row) for row in matrix):
        raise ValueError("expected a square zero-one matrix")
    if side < 2:
        return matrix[0][0] if side else 1
    core, size, representatives = fixed_panel_core(side)
    schedule = list(registered_moduli(size, side**2, stride=3))
    repeats = (12*len(schedule)).bit_length() | 1
    primes, residues = [], []
    for triples, prime in schedule:
        rows, sites, join = frozen_extension(core, size, 1, triples)
        assert registered_prime(sites) == prime
        head = matrix_target(matrix, sites, representatives)
        sample = registered_sampler(rows, sites, join, evaluate, rng)
        votes = Counter(corrected_core_value(head, prime, sample, rng) for _ in range(repeats))
        winning, count = votes.most_common(1)[0]
        if winning is None or 2*count <= repeats:
            return None
        primes.append(prime)
        residues.append(winning)
    answer = integer_from_residues(primes, residues)
    return answer if answer <= 1 << (side**2) else None
