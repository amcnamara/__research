"""Select a single Horn head at each clause and construct exact-five SAT inputs with one seed."""

from collections import Counter, defaultdict
from dataclasses import dataclass

import networkx as nx

from a_received_common_orientation_for_signed_nomination_costs import common_nomination_word
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from css_regular_recognition import linear_solve
from identifying_left_queries_from_opposite_folded_banks import NativeQueryBanks
from independent_separating_parities_for_two_scope_sat import read_scopes, residual_cycles
from joint_projection_clause_forest import horn_word
from marked_cographic_syndromes_on_antipodal_horn_regions import cographic_nomination_word
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import is_exchange, sparse_edge_word
from projecting_signed_horn_regions_to_matching_constraints import regional_edge_word
from reading_variable_consistency_rings_from_signed_sat_clauses import read_ring
from recovering_original_clauses_from_repeated_query_evaluations import marked_relations, recover_original
from recovering_two_nomination_modes_from_signed_horn_pins import two_mode_word
from selecting_two_matchings_from_the_signed_sat_ring import product_choices_from_corners
from signed_regular_circuits_for_antipodal_horn_words import regular_nomination_word
from ternary_edge_factors_from_signed_sat_clauses import edge_source_word, signed_tables, table_word
from two_preselected_sat_ring_matchings_against_hidden_heads import labels_from_short_word, shortened_parent
from weighted_joins_at_shared_signed_horn_orientations import block_nomination_word
from pair_projections_of_matchings_on_signed_horn_requests import projected_nomination_word


def gated_work(source):
    if not source or any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row for row in source):
        raise ValueError("expected a nonempty proper ternary SAT input")
    top = max(abs(v) for row in source for v in row)
    t = top+1
    seeds = tuple(range(top+2, top+5))
    work = [seeds]
    for j, s in enumerate(seeds):
        helper = top+5+j
        work.extend(((-s, t, helper), (-s, t, -helper)))
    for j, (a, b, c) in enumerate(source):
        d = top+8+j
        work.extend(((-t, a, d), (-d, b, c)))
    return tuple(work)


def one_seed_parent(source):
    return split_work(gated_work(source))


def split_work(work):
    occ = defaultdict(list)
    rows = []
    for j, row in enumerate(work):
        copies = tuple(range(3*j+1, 3*j+4))
        rows.append(tuple(c if v > 0 else -c for v, c in zip(row, copies)))
        for v, c in zip(row, copies):
            occ[abs(v)].append(c)
    size = 3*len(work)
    for cycle in occ.values():
        if len(cycle) < 2:
            raise ValueError("each source variable must have at least two occurrences")
        for j, x in enumerate(cycle):
            after = cycle[(j+1) % len(cycle)]
            p = size+x
            rows.extend(((-x, after, p), (-x, after, -p)))
    for j in range(size):
        rows.append(tuple(-(size+1+(j+k) % size) for k in range(3)))
    return tuple(rows)


def three_branch_parent(sources):
    if len(sources) != 3 or any(not rows for rows in sources):
        raise ValueError("supply a nonempty ternary formula at each of three heads")
    if any(len(row) != 3 or 0 in row or len(set(map(abs, row))) != 3 for rows in sources for row in rows):
        raise ValueError("the program expects proper ternary clauses")
    top = max(abs(v) for rows in sources for row in rows for v in row)
    seeds = tuple(range(top+1, top+4))
    fresh = seeds[-1]
    work = [seeds]
    for s, rows in zip(seeds, sources, strict=True):
        for a, b, c in rows:
            fresh += 1
            work.extend(((-s, a, fresh), (-fresh, b, c)))
    return split_work(work)


def read_split(rows):
    """Recover work literals from paired implications and the distinct private padding names."""
    groups = defaultdict(list)
    for row in rows:
        ordered = tuple(sorted(row, key=abs))
        groups[tuple(map(abs, ordered))].append(ordered)
    after = {}
    padding = set()
    singles = []
    for scope, local in groups.items():
        if len(local) == 1:
            singles.append(local[0])
            continue
        if len(local) != 2:
            raise ValueError("expected two opposite pad signs on every repeated scope")
        differ = [j for j, v in enumerate(local[0]) if v != local[1][j]]
        if len(differ) != 1:
            raise ValueError("a repeated scope has no unique padding direction")
        k, = differ
        other = sorted(v for j, v in enumerate(local[0]) if j != k)
        if other[0] >= 0 or other[1] <= 0 or -other[0] in after or scope[k] in padding:
            raise ValueError("the split packet is not a directed implication")
        after[-other[0]] = other[1]
        padding.add(scope[k])
    if not after or set(after.values()) != after.keys() or padding.intersection(after):
        raise ValueError("the work-copy implications do not form a cycle cover")
    owner = {}
    group = 0
    for v in sorted(after):
        if v in owner:
            continue
        group += 1
        x = v
        while x not in owner:
            owner[x] = group
            x = after[x]
        if x != v:
            raise ValueError("a copy cycle does not close")
    work = []
    used = set()
    for row in singles:
        names = set(map(abs, row))
        if names <= padding and all(v < 0 for v in row):
            continue
        if not names <= owner.keys() or used.intersection(names):
            raise ValueError("a work row overlaps another or uses a padding variable")
        used.update(names)
        work.append(tuple(owner[abs(v)] if v > 0 else -owner[abs(v)] for v in row))
    if used != owner.keys():
        raise ValueError("a signal copy has no work row")
    return tuple(work), owner, padding


@dataclass
class Gate:
    seed: tuple
    active: int
    seed_helpers: set
    source: tuple
    auxiliaries: tuple


def released_rows(work, incidence, trigger, used):
    source = []
    auxiliaries = []
    for j in sorted(set(incidence[trigger])-used):
        first = work[j]
        aux = [d for d in first if d > 0 and len(incidence[d]) == 2]
        if -trigger not in first or len(aux) != 1:
            raise ValueError("the active gate needs a unique private two-use auxiliary")
        d, = aux
        k, = (i for i in incidence[d] if i != j)
        other = work[k]
        if k in used or -d not in other:
            raise ValueError("the released clause has no negative auxiliary")
        head, = (v for v in first if v not in (-trigger, d))
        source.append((head, *(v for v in other if v != -d)))
        auxiliaries.append(d)
        used.update((j, k))
    return tuple(source), tuple(auxiliaries)


def read_gate(work):
    incidence = defaultdict(list)
    for j, row in enumerate(work):
        for v in row:
            incidence[abs(v)].append(j)
    seeds = [j for j, row in enumerate(work) if all(v > 0 for v in row)]
    if len(seeds) != 1:
        raise ValueError("expected one positive starting row")
    seed = work[seeds[0]]
    used = set(seeds)
    active = set()
    pins = set()
    for s in seed:
        guards = set(incidence[s])-used
        if len(guards) != 2:
            raise ValueError("a seed lacks its two guarded implications")
        i, j = guards
        a, b = set(work[i]), set(work[j])
        shared = a & b
        if -s not in shared or len(shared) != 2 or len(a-b) != 1 or (a-b) != {-v for v in b-a}:
            raise ValueError("the seed implications disagree on their target")
        active.update(shared-{-s})
        pins.update(map(abs, a-b))
        used.update(guards)
    if len(active) != 1 or min(active) < 1:
        raise ValueError("there is no common positive activation")
    t, = active
    source, auxiliaries = released_rows(work, incidence, t, used)
    if len(used) != len(work) or not source:
        raise ValueError("the gate does not cover the split input")
    return Gate(seed, t, pins, tuple(source), tuple(auxiliaries))


def parity_source_word(rows):
    groups = defaultdict(set)
    names = sorted({abs(v) for row in rows for v in row})
    index = {v: j for j, v in enumerate(names)}
    for row in rows:
        ordered = sorted(row, key=abs)
        groups[tuple(map(abs, ordered))].add(sum((v < 0) << j for j, v in enumerate(ordered)))
    equations = []
    for scope, holes in groups.items():
        parity = {h.bit_count() % 2 for h in holes}
        if len(set(scope)) != 3 or len(holes) != 4 or len(parity) != 1:
            raise ValueError("the restored source has a nonparity clause group")
        equations.append((sum(1 << index[v] for v in scope), 1-parity.pop()))
    solution = linear_solve(equations)
    if solution is None:
        return None
    return {v: solution >> i & 1 for v, i in index.items()}


def recover_one_seed(rows, requested, solve_source):
    work, owner, padding = read_split(rows)
    gate = read_gate(work)
    old = solve_source(gate.source)
    if old is None:
        return None
    old.update(dict.fromkeys(gate.seed_helpers, 0))
    old.update(dict.fromkeys(gate.seed, 0))
    chosen = min(gate.seed) if requested is None else owner[requested]
    if chosen not in gate.seed:
        raise ValueError("the requested copy is not a seed")
    old[chosen] = old[gate.active] = 1
    for d, (a, _, _) in zip(gate.auxiliaries, gate.source, strict=True):
        old[d] = int(not (old[abs(a)] ^ (a < 0)))
    full = {v: old[g] for v, g in owner.items()} | dict.fromkeys(padding, 0)
    if any(not any(full[abs(v)] ^ (v < 0) for v in row) for row in rows):
        raise ValueError("the restored gate word fails the input")
    return full


def recover_branches(rows, requested, solve_source):
    work, owner, padding = read_split(rows)
    incidence = defaultdict(list)
    for j, row in enumerate(work):
        for v in row:
            incidence[abs(v)].append(j)
    root, = (j for j, row in enumerate(work) if all(v > 0 for v in row))
    seeds = work[root]
    used = {root}
    branches = {s: released_rows(work, incidence, s, used) for s in seeds}
    if len(used) != len(work) or any(not old for old, _ in branches.values()):
        raise ValueError("the three seed branches do not cover the recovered program")
    eligible = seeds if requested is None else (owner[requested],)
    unsupported = False
    for s in eligible:
        source, auxiliaries = branches[s]
        try:
            solution = solve_source(source)
        except ValueError:
            unsupported = True
            continue
        if solution is None:
            continue
        old = dict.fromkeys(incidence, 0)
        old.update(solution)
        old[s] = 1
        for d, (a, _, _) in zip(auxiliaries, source, strict=True):
            old[d] = int(not (old[abs(a)] ^ (a < 0)))
        full = {v: old[g] for v, g in owner.items()} | dict.fromkeys(padding, 0)
        if any(not any(full[abs(v)] ^ (v < 0) for v in row) for row in rows):
            raise ValueError("the selected branch fails the received clauses")
        return full
    if unsupported:
        raise ValueError("some eligible branch lies outside this source solver")
    return None


def recover_one_seed_affine(rows, requested=None):
    return recover_one_seed(rows, requested, parity_source_word)


def recover_branch_affine(rows, requested=None):
    return recover_branches(rows, requested, parity_source_word)


def recover_direct_edge_word(rows, required):
    work, owner, padding = read_split(rows)
    tables = signed_tables(work)
    pinned = {owner[v] for v in required}
    if any(mask and not is_exchange(mask) for mask in tables.values()):
        source, _ = sparse_edge_word(work, tables, pinned)
        if source is None:
            return None, "inconsistent pinned direct relaxation"
        full = {v: source[g] for v, g in owner.items()} | dict.fromkeys(padding, 0)
        perfect = all(any(source[abs(v)] ^ (v < 0) for v in row) for row in work)
        return full, "decoded direct pinned source" if perfect else "relaxed direct edge source"
    constrained = {}
    for scope, allowed in tables.items():
        high = sum(1 << j for j, v in enumerate(scope) if v in pinned)
        consistent = sum(1 << x for x in range(8) if x & high == high)
        constrained[scope] = allowed & consistent
    source = table_word(constrained)
    mode = "decoded direct edge source"
    if source is None and pinned:
        source = table_word(tables)
        mode = "conflicting direct roots"
    if source is None:
        return None, "inconsistent direct edge source"
    full = {v: source[g] for v, g in owner.items()} | dict.fromkeys(padding, 0)
    if any(not any(full[abs(v)] ^ (v < 0) for v in row) for row in rows):
        raise ArithmeticError("the restored direct word fails the received parent")
    return full, mode


def choose_component_word(rows, required):
    if len(required) <= 1:
        requested = next(iter(required), None)
        for solver, kind in ((parity_source_word, "affine"), (edge_source_word, "ternary edge")):
            for decode in (recover_branches, recover_one_seed):
                try:
                    word = decode(rows, requested, solver)
                except ValueError:
                    continue
                status = "inconsistent" if word is None else "decoded"
                return word, f"{status} {kind} source"
    try:
        return recover_direct_edge_word(rows, required)
    except ValueError:
        return None, "sparse initial failures"


def heads_for_word(rows, word, required_heads=()):
    choices = []
    for row in rows:
        positive = [j for j, v in enumerate(row) if v > 0]
        fixed = [j for j in positive if row[j] in required_heads] if len(positive) == 3 else []
        if len(fixed) > 1:
            raise ValueError("a seed clause cannot have two retained heads")
        choices.append(fixed[0] if fixed else next((j for j in positive if word[row[j]]), positive[0] if positive else 0))
    return choices


def horn_matchings(layer, counts, heads):
    omitted = set()
    for row, selected in zip(layer.clauses, heads, strict=True):
        for j, a in enumerate(row):
            if j == selected:
                omitted.update((a.z, a.t))
            else:
                omitted.add(a.y)
    _, _, ends = read_scopes(counts)
    pair = (set(), set())
    for cycle in residual_cycles(ends, omitted):
        for i, (v, _, _) in enumerate(cycle):
            pair[i % 2].add(v)
    short, units = shortened_parent(layer, pair)
    if units or any(sum(v > 0 for v in row) > 1 for row in short):
        raise ArithmeticError("the all-y omitted schedule lost the Horn restriction")
    return pair, short


def policy_for_heads(layer, counts, heads, fallback):
    pair, horn = horn_matchings(layer, counts, heads)
    sites = max(abs(v) for row in layer.old for v in row)
    least = horn_word(sites, horn)
    word = fallback if least is None else dict(enumerate(least, 1))
    labels, switches, lost = labels_from_short_word(layer, counts, pair, word)
    return pair, labels, switches, lost


def acquire_horn_heads(counts, *, required_heads=()):
    layer = read_ring(counts)
    zero = {abs(v): 0 for row in layer.old for v in row}
    required = set(required_heads)
    if not required <= {v for row in layer.old if all(a > 0 for a in row) for v in row}:
        raise ValueError("a requested root head is not in a positive seed")
    heads = heads_for_word(layer.old, zero, required)
    default = policy_for_heads(layer, counts, heads, zero)
    if not default[-1]:
        return heads, default, "default Horn closure"
    graph = nx.Graph()
    for a, b, c in layer.old:
        graph.add_edges_from(((abs(a), abs(b)), (abs(b), abs(c))))
    owner = {v: i for i, sites in enumerate(nx.connected_components(graph)) for v in sites}
    parts = defaultdict(list)
    for row in layer.old:
        parts[owner[abs(row[0])]].append(row)
    decoded = dict(zero)
    modes = set()
    for rows in parts.values():
        fixed = {a for row in rows for a in row if a in required}
        word, mode = choose_component_word(rows, fixed)
        modes.add(mode)
        if word is not None:
            decoded.update(word)
    heads = heads_for_word(layer.old, decoded, required)
    policy = policy_for_heads(layer, counts, heads, decoded)
    if all(mode.startswith("decoded ") for mode in modes) and policy[-1]:
        raise ArithmeticError("the decoded heads have no Horn model")
    return heads, policy, ", ".join(sorted(modes))


def acquire_regional_horn_heads(counts, *, matroid=False, modes=False, cographic=False, regular=False, common=False,
                                blocks=False, conflicts=False, condition_pairs=False, joint_conflicts=False):
    layer = read_ring(counts)
    work, owner, padding = read_split(layer.old)
    tables = signed_tables(work)
    if conflicts or condition_pairs or joint_conflicts:
        candidate = projected_nomination_word(tables, rows=work, condition_pairs=condition_pairs, joint=joint_conflicts)
        if candidate is None:
            return None
        source, missing, _ = candidate
        mode = "decoded matching conflicts from the signed nominations"
    elif blocks or common:
        solver = block_nomination_word if blocks else common_nomination_word
        candidate = solver(tables, rows=work)
        if candidate is None:
            return None
        source, missing, _ = candidate
        mode = "decoded weighted orientation blocks" if blocks else "decoded signed nominations after one received orientation"
    elif regular or cographic:
        solver = regular_nomination_word if regular else cographic_nomination_word
        candidate = solver(tables, rows=work)
        if candidate is None:
            return None
        source, missing, _ = candidate
        mode = "decoded signed orientations by a regular circuit" if regular else "decoded signed orientations by a marked cographic cut"
    elif modes:
        candidate = two_mode_word(tables, rows=work)
        if candidate is None:
            return None
        source, missing, _ = candidate
        mode = "decoded two signed nomination modes"
    elif matroid:
        source, missing, _, _ = NominationRegions(tables, rows=work).fit()
        mode = "decoded direct matroid nominations"
    else:
        source = regional_edge_word(tables)
        if source is None:
            return None
        missing = 0
        mode = "decoded direct Horn regions"
    full = {v: source[g] for v, g in owner.items()} | dict.fromkeys(padding, 0)
    heads = heads_for_word(layer.old, full)
    policy = policy_for_heads(layer, counts, heads, full)
    if policy[-1] > missing:
        raise ArithmeticError("the shortened Horn disagreement exceeded the regional word loss")
    return heads, policy, mode


def native_horn_head_word(printed, *, regions=False, matroid=False, modes=False, cographic=False, regular=False,
                          common=False, blocks=False, conflicts=False, condition_pairs=False, joint_conflicts=False):
    source = NativeQueryBanks.read(printed, support_only=True)
    relations, union = marked_relations(source.supports)
    original = recover_original(relations, union)
    counts = Counter(original.clauses)
    if regions or matroid or modes or cographic or regular or common or blocks or conflicts or condition_pairs or joint_conflicts:
        result = acquire_regional_horn_heads(counts, matroid=matroid, modes=modes, cographic=cographic, regular=regular,
                                             common=common, blocks=blocks, conflicts=conflicts,
                                             condition_pairs=condition_pairs, joint_conflicts=joint_conflicts)
    else:
        result = acquire_horn_heads(counts)
    if result is None:
        raise ValueError("the recognized direct region problem has no satisfying word")
    heads, (_, corners, _, _), mode = result
    raw = {}
    for chosen, (_, choices) in zip(product_choices_from_corners(corners, original, relations), relations, strict=True):
        raw.update(choices[chosen])
    native, loss = source.lift_with_loss(raw)
    return native, loss, heads, mode
