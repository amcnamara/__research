"""Read original SAT variables and clauses from anonymous repeated signed query supports."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from identifying_left_queries_from_opposite_folded_banks import NativeQueryBanks, bank_scopes
from recover_signed_stars_from_pauli_fibers import potentials
from removing_copy_indices_from_complete_signed_stars import components


def marked_cycles(sites, marks):
    """A tree gives every raw bit as an affine function of the chosen color coefficients."""
    colors = sorted(set(marks.values()))
    units = {color: 1 << k for k, color in enumerate(colors)}
    graph = defaultdict(list)
    for (a, b, h), color in marks.items():
        graph[a].append((b, 1 ^ h, units[color]))
        graph[b].append((a, 1 ^ h, units[color]))
    root = min(sites)
    paths = {root: (0, 0)}
    stack = [root]
    checks = set()
    while stack:
        a = stack.pop()
        linear, offset = paths[a]
        for b, phase, unit in graph[a]:
            candidate = linear ^ unit, offset ^ phase
            if b not in paths:
                paths[b] = candidate
                stack.append(b)
            else:
                other, bit = paths[b]
                checks.add((candidate[0] ^ other, candidate[1] ^ bit))
    if paths.keys() != sites:
        raise ValueError("the single-entry moves do not connect the received mask names")
    return colors, paths, checks


def colored_scope_edges(scopes):
    """Keep tokens that select exactly one arm of every incident bank."""
    for sites, indices, local in scopes:
        presence = defaultdict(lambda: [0, 0])
        for k, arms in enumerate(local):
            for side, arm in enumerate(arms):
                for edge in arm:
                    presence[edge][side] |= 1 << k
        all_banks = (1 << len(indices))-1
        marks = {edge: left for edge, (left, right) in presence.items()
                 if not left & right and left | right == all_banks}
        yield sites, indices, marks


def read_marked_scopes(supports):
    _, scopes = bank_scopes(supports)
    for sites, indices, marks in colored_scope_edges(scopes):
        yield indices, marked_cycles(sites, marks)


def marked_relations(supports):
    """Read domain labels on signed edges and test all common labels on the same cycle basis."""
    relations, union = [], []
    for indices, (colors, paths, checks) in read_marked_scopes(supports):
        surviving = (1 << len(colors))-1
        for coefficients, rhs in checks:
            surviving &= coefficients if rhs else ~coefficients
        labels = [tuple(mask >> k & 1 for k in range(len(indices))) for mask in colors]
        words = {label: {x: offset ^ (linear >> j & 1) for x, (linear, offset) in paths.items()}
                 for j, label in enumerate(labels) if surviving >> j & 1}
        if not words:
            raise ValueError("the signed cycles have no evaluation common to all contributing clauses")
        relations.append((indices, words))
        union.append(set(labels))
    return relations, union


@dataclass
class OriginalClauses:
    clauses: tuple
    bank_literals: dict
    local_axes: list

    def original_word(self, labels):
        word = {}
        for axes, label in zip(self.local_axes, labels, strict=True):
            for k, v in axes:
                bit = label[k] ^ (v < 0)
                if word.setdefault(abs(v), bit) != bit:
                    raise ValueError("the scope choices disagree on an original bit")
        if any(not any(word[abs(v)] ^ (v < 0) for v in clause) for clause in self.clauses):
            raise ValueError("the decoded word fails an original clause")
        return word

    def scope_choices(self, original, relations):
        result = []
        for axes, (_, words) in zip(self.local_axes, relations, strict=True):
            chosen = [label for label in words
                      if all(label[k] == original[abs(v)] ^ (v < 0) for k, v in axes)]
            if len(chosen) != 1:
                raise ValueError("the specified original word has no unique feasible local evaluation")
            result.append(chosen[0])
        return result


def recover_original(relations, union):
    """Use cut multiplicities on the union, then project feasible labels onto each old triple."""
    differences = defaultdict(dict)
    local = []
    for (indices, words), candidates in zip(relations, union, strict=True):
        labels = sorted(candidates)
        if not labels or not words.keys() <= candidates:
            raise ValueError("missing domain labels")
        full = (1 << len(labels))-1
        cuts = defaultdict(list)
        for k, bank in enumerate(indices):
            cut = sum(label[k] << j for j, label in enumerate(labels))
            canonical = min(cut, full ^ cut)
            cuts[canonical].append((k, bank, int(canonical != cut)))
        maximum = max(map(len, cuts.values()))
        axes = []
        for cut, occurrences in cuts.items():
            if 2*len(occurrences) <= maximum:
                continue
            pos, root, phase = occurrences[0]
            axes.append((pos, root, cut))
            for _, bank, other in occurrences:
                bit = phase ^ other
                if differences[root].setdefault(bank, bit) != bit:
                    raise ValueError("a dictator comparison reverses its prior sign")
                differences[bank][root] = bit
        peers = {k: set() for k, _, _ in axes}
        for (k, _, left), (j, _, right) in combinations(axes, 2):
            parity = left ^ right
            if min(parity, full ^ parity) not in cuts:
                peers[k].add(j)
                peers[j].add(k)
        triples = list(components(peers))
        if any(len(t) != 3 or any(len(peers[k]) != 2 for k in t) for t in triples):
            raise ValueError("the recovered same-triple relation does not partition the old sites")
        local.append(([(k, bank) for k, bank, _ in axes], triples))
    phase = potentials(differences)
    bank_literals = {}
    for v, group in enumerate(sorted(components(differences), key=min), 1):
        anchor = min(group)
        for bank in group:
            bank_literals[bank] = -v if phase[bank] ^ phase[anchor] else v
    original = set()
    local_axes = []
    for (axes, triples), (_, words) in zip(local, relations):
        named = {k: bank_literals[bank] for k, bank in axes}
        local_axes.append(tuple(named.items()))
        for triple in triples:
            positions = sorted(triple, key=lambda k: abs(named[k]))
            allowed = {sum((label[k] ^ (named[k] < 0)) << j for j, k in enumerate(positions)) for label in words}
            for missing in set(range(8))-allowed:
                original.add(tuple((-1 if missing >> j & 1 else 1)*abs(named[k]) for j, k in enumerate(positions)))
    return OriginalClauses(tuple(sorted(original)), bank_literals, local_axes)


def original_from_native(printed, anchor_size=5):
    """Return the recovered formula and a map taking its assignments to verified native words."""
    source = NativeQueryBanks.read(printed, anchor_size)
    relations, union = marked_relations(source.supports)
    original = recover_original(relations, union)

    def lift(word):
        raw = {}
        for label, (_, witnesses) in zip(original.scope_choices(word, relations), relations):
            raw.update(witnesses[label])
        return source.lift(raw)

    return original, lift
