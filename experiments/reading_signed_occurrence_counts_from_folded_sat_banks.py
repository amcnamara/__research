"""Read the multiplicities of the original signed clauses from explicit complete banks."""

from collections import Counter, defaultdict

from identifying_left_queries_from_opposite_folded_banks import NativeQueryBanks, bank_scopes
from recovering_original_clauses_from_repeated_query_evaluations import (
    colored_scope_edges, marked_relations, recover_original,
)


def exclusive_clause_domains(axes, marks, triples):
    """Identify the clause product of each exclusive mask."""
    axes = sorted(axes, key=lambda a: abs(a[1]))
    names = [abs(v) for _, v in axes]
    positions = {v: i for i, v in enumerate(names)}
    if sorted(v for scope in triples for v in scope) != names:
        raise ValueError("the signed scopes do not partition the recovered local sites")
    depth = len(triples)
    color_words = {}
    incident = defaultdict(set)
    for (a, b, _), color in marks.items():
        if color not in color_words:
            color_words[color] = sum((((color >> k & 1) ^ (v < 0)) << j)
                                     for j, (k, v) in enumerate(axes))
        incident[a].add(color)
        incident[b].add(color)
    if len(set(color_words.values())) != len(color_words):
        raise ValueError("two union colors have the same named raw evaluation")
    domains = {}
    exclusive = {}
    for v, colors in incident.items():
        if len(colors) != 7**depth:
            continue
        key = frozenset(colors)
        if key not in domains:
            words = [color_words[c] for c in colors]
            rows = []
            for scope in triples:
                seen = {sum((word >> positions[name] & 1) << k for k, name in enumerate(scope))
                        for word in words}
                missing = set(range(8)) - seen
                if len(missing) != 1:
                    raise ValueError("an exclusive mask does not expose one missing corner per clause")
                corner = missing.pop()
                rows.append(tuple(-name if corner >> k & 1 else name for k, name in enumerate(scope)))
            domains[key] = tuple(rows)
        exclusive[v] = domains[key]
    return exclusive


def counts_from_laws(clauses, bank_literals, exclusive, law):
    """Marginalize a signed dictator at each old variable and round the five occurrence counts."""
    incident = defaultdict(set)
    for row in clauses:
        for literal in row:
            incident[abs(literal)].add(row)
    assigned = set()
    multiplicity = {}
    for q, literal in bank_literals.items():
        v = abs(literal)
        if v in assigned:
            continue
        masses = Counter()
        for (a, b, _), probability in law(q).items():
            left, right = exclusive.get(a), exclusive.get(b)
            if left is not None and right is not None and left != right:
                raise ValueError("an edge joins two different exclusive domains")
            for row in left or right or ():
                masses[row] += probability
        counts = {row: round(5*masses[row]) for row in incident[v]}
        if min(counts.values()) < 1 or sum(counts.values()) != 5:
            raise ValueError("the recovered raw signed counts do not give degree five")
        for row, count in counts.items():
            if multiplicity.setdefault(row, count) != count:
                raise ValueError("the endpoints of an original row read different counts")
        assigned.add(v)
    if assigned != incident.keys():
        raise ValueError("an original site has no dictator query")
    return multiplicity


def signed_occurrences(supports, original):
    banks, scopes = bank_scopes(supports)
    triples = {tuple(map(abs, clause)) for clause in original.clauses}
    exclusive = {}
    for (_, _, marks), axes in zip(colored_scope_edges(scopes), original.local_axes, strict=True):
        names = {abs(v) for _, v in axes}
        local = sorted(t for t in triples if names.issuperset(t))
        exclusive.update(exclusive_clause_domains(axes, marks, local))

    def law(q):
        pair = tuple(frozenset(arm) for arm in banks[q])
        _, normalized = supports[pair]
        if normalized is None:
            raise ValueError("the dictator query requires its conditional fresh-record frequencies")
        return normalized[0]

    return counts_from_laws(original.clauses, original.bank_literals, exclusive, law)


def read_weighted_original(printed):
    source = NativeQueryBanks.read(printed, mixed_means=True)
    relations, union = marked_relations(source.supports)
    original = recover_original(relations, union)
    return source, relations, original, signed_occurrences(source.supports, original)
