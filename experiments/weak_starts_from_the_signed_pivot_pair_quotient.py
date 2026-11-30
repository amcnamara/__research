"""Acquire a coherent comparison word from the signed marks of paired pivot copies."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import reduce
from itertools import combinations

import networkx as nx

from affine_heat_bath_on_received_signed_marks import AffineMarkBath
from css_regular_recognition import linear_solve
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, exterior_pair, rename_marks
from recovering_signed_five_row_paths import recover_printed_junctions
from repeated_star_parities_in_the_signed_socket_lift import recover
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def adjacent_quotient(rows, ordered_pivots):
    """Only adjacency of successive pairs is used. The copy multiplicity is unknown."""
    if len(ordered_pivots)%2:
        raise ValueError("the printed pivot count must be even")
    pairs = zip(ordered_pivots[::2], ordered_pivots[1::2])
    return recover(rows, pairs)


def signed_type_counts(coordinates, received_marks):
    """A received record contains four distinct named sites, a target and its weight."""
    counts = defaultdict(Counter)
    for sites, target, weight in received_marks:
        labels = [coordinates[v] for v in sites]
        scope = tuple(sorted(t for t, _ in labels))
        if len(scope) != 4 or len(set(scope)) != 4 or target not in (0, 1) or weight <= 0:
            raise ValueError("expected a positive weighted signed quartet on distinct types")
        counts[scope][target ^ (sum(g for _, g in labels)%2)] += weight
    return counts


def minimum_block(vertices, counts):
    """Return an exact minimizer. A bounded optimization call accelerates larger tables."""
    names = sorted(vertices)
    positions = {v: i for i, v in enumerate(names)}
    terms = [(sum(1<<positions[v] for v in scope), (weights.get(0, 0), weights.get(1, 0)))
             for scope, weights in counts.items()]
    def cost(word):
        return sum(weights[1^((mask&word).bit_count()%2)] for mask, weights in terms)

    # When all unequal-weight preferences are compatible their rowwise lower bound is attained.
    best = linear_solve((mask, int(weights[1] > weights[0])) for mask, weights in terms
                        if weights[0] != weights[1])
    if best is None and len(names)>16:
        try:
            import z3
        except ImportError:
            pass
        else:
            solver = z3.Optimize()
            solver.set(rlimit=750000)
            bits = [z3.Bool(f"site_{i}") for i in range(len(names))]
            # Collapse columns with identical coefficients before asking the optimizer.
            column = defaultdict(list)
            for i in range(len(names)):
                column[tuple(j for j, (m, _) in enumerate(terms) if (m>>i)&1)].append(i)
            for group in column.values():
                solver.add(*(z3.Not(bits[i]) for i in group[1:]))
            penalties = []
            for mask, weights in terms:
                parity = reduce(z3.Xor, (bit for i, bit in enumerate(bits) if (mask>>i)&1))
                penalties.append(z3.If(parity, weights[0], weights[1]))
            objective = solver.minimize(z3.Sum(penalties))
            if solver.check()==z3.sat:
                model = solver.model()
                candidate = sum(1<<i for i, bit in enumerate(bits) if z3.is_true(model.eval(bit)))
                if z3.is_int_value(objective.lower()) and objective.lower().as_long()==cost(candidate):
                    best = candidate
    if best is None:
        best = min(range(1<<len(names)), key=cost)
    return {v: (best>>i)&1 for i, v in enumerate(names)}, cost(best)


def minimum_coherent_word(counts, state_limit):
    """Optimize even quartet factors independently on blocks sharing articulation sites."""
    graph = nx.Graph()
    for scope in counts:
        graph.add_edges_from(combinations(scope, 2))
    blocks = list(nx.biconnected_components(graph))
    if any(1<<len(block)>state_limit for block in blocks):
        return None
    membership = defaultdict(list)
    for index, block in enumerate(blocks):
        for v in block:
            membership[v].append(index)
    tables = [dict() for _ in blocks]
    for scope, weights in counts.items():
        i = min(scope, key=lambda v: len(membership[v]))
        block, = (j for j in membership[i] if set(scope)<=blocks[j])
        tables[block][scope] = weights
    chosen = [minimum_block(block, table) for block, table in zip(blocks, tables)]
    word = {}
    done, expanded = set(), set()
    for root in range(len(blocks)):
        if root in done:
            continue
        stack = [(root, None)]
        while stack:
            j, shared = stack.pop()
            if j in done:
                continue
            done.add(j)
            local = chosen[j][0]
            flip = (local[shared]^word[shared]) if shared is not None else 0
            for v, value in local.items():
                value ^= flip
                if v in word and word[v]!=value:
                    raise ArithmeticError("incompatible values at a block articulation")
                word[v] = value
                if v not in expanded:
                    expanded.add(v)
                    stack.extend((other, v) for other in membership[v] if other!=j)
    loss = sum(weights.get(1^(sum(word[v] for v in scope)%2), 0) for scope, weights in counts.items())
    if loss!=sum(value for _, value in chosen):
        raise ArithmeticError("the lifted word missed a block optimum")
    return word, loss


def acquire_reference(coordinates, received_marks, exterior_sites, state_limit):
    counts = signed_type_counts(coordinates, received_marks)
    result = minimum_coherent_word(counts, state_limit)
    if result is None:
        return None
    word, loss = result
    return {v: word.get(coordinates[v][0], 0)^coordinates[v][1]
            for v in exterior_sites}, loss


def draw_error_kernel(reference, wrong_masks, names, rng):
    """Draw a full named word uniformly with every discrepancy of the reference still wrong."""
    fair = rng.getrandbits(names)
    shift = linear_solve((mask, (mask&fair).bit_count()%2) for mask in wrong_masks)
    return reference ^ fair ^ shift


def balanced_start(coordinates, reference, covered, *, preserve_errors=True):
    """Balance the recovered signed types, with comparator-error endpoints held fixed."""
    groups = defaultdict(list)
    for v in reference:
        groups[coordinates[v][0]].append(v)
    old = {}
    for sites in groups.values():
        ordered = sorted(sites, key=lambda v: (v not in covered, v))
        fixed = sum(v in covered for v in sites)
        keep = max(fixed, len(sites)//2) if preserve_errors else len(sites)//2
        for i, v in enumerate(ordered):
            old[v] = reference[v]^int(i>=keep)
    return old


def smallest_connector_types(coordinates, exterior_sites):
    sizes = Counter(coordinates[v][0] for v in exterior_sites)
    levels = sorted(set(sizes.values()))
    if len(levels)<2 or levels[1]<=4*levels[0]:
        return set()
    return {t for t, n in sizes.items() if n==levels[0]}


@dataclass
class InitializedDraw:
    initial: dict
    exterior: dict
    reference_errors: int
    measured_errors: int
    native_costs: tuple
    native_words: tuple


def received_pivot_quotient(printed, received_marks=None, ordered_pivots=None):
    """Read the paired stars and signed cyclic records from either numbered native print."""
    rows, decorated, mapping = recover_printed_junctions(printed)
    inverse = {abs(image): v for v, image in mapping.items()}
    groups = role_rows(rows)
    order = list(groups) if ordered_pivots is None else [inverse[v] for v in ordered_pivots]
    quotient = adjacent_quotient(rows, order)
    if received_marks is None:
        marked = {}
        for j, p in enumerate(order):
            a,b = divmod(j%225, 15)
            star = groups[p]
            positive = [row for row in star if row[0] > 0]
            negative = [row for row in star if row[0] < 0]
            marked[p] = exterior_pair(positive[a]), exterior_pair(negative[b])
    else:
        marked = rename_marks(received_marks, inverse)
    checks = MarkedComparisons(rows, marked, set(groups))
    records = [(tuple(v for pair in marked[p] for v in pair), checks.probes[p][1], 1) for p in order]
    return rows, decorated, mapping, checks, records, quotient.coordinates


def score_native_orientations(printed, rows, decorated, mapping, checks, exterior):
    costs, words = [], []
    for flip in (0,1):
        raw = optimal_word(checks.sampler.rows, {v:bit^flip for v,bit in exterior.items()})
        errors = loss(rows,raw)
        words.append(_physical_word(printed,rows,decorated,mapping,raw,errors))
        costs.append(errors)
    return tuple(costs), tuple(words)


def numbered_native_sweep(printed, rng, *, received_marks=None, ordered_pivots=None, state_power=3):
    """Use just the numbered native clauses by default; optional physical tags carry a renaming."""
    if type(state_power) is not int or state_power<1:
        raise ValueError("expected a positive block enumeration exponent")
    printed = tuple(printed)
    rows, decorated, mapping, checks, records, coordinates = received_pivot_quotient(
        printed, received_marks, ordered_pivots)
    names = checks.sampler.names
    fitted = acquire_reference(coordinates, records, names, max(2,len(records))**state_power)
    if fitted is None:
        return None
    reference, error_count = fitted
    private = smallest_connector_types(coordinates, names)
    covered = set()
    for sites, target, _ in records:
        if (sum(reference[v] for v in sites)%2!=target or
                any(coordinates[v][0] in private for v in sites)):
            covered.update(sites)
    initial = balanced_start(coordinates,reference,covered)
    packed = sum(initial[v]<<i for i,v in enumerate(names))
    bath = AffineMarkBath.from_checks(checks)
    after = bath.step(packed,rng).word
    exterior = {v: (after>>i)&1 for i,v in enumerate(names)}
    costs, words = score_native_orientations(printed, rows, decorated, mapping, checks, exterior)
    def physical(bits):
        return {abs(mapping[v]): bit^(mapping[v]<0) for v,bit in bits.items()}
    return InitializedDraw(physical(initial),physical(exterior),error_count,bath.failures(after),
                           costs,words)
