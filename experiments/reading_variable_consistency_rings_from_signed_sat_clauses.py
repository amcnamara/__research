"""Recover a proper SAT parent and its named witness map from a concealed two-scope print."""

from collections import Counter
from dataclasses import dataclass

import networkx as nx

from independent_separating_parities_for_two_scope_sat import read_scopes
from reading_signed_occurrence_counts_from_folded_sat_banks import read_weighted_original


def bits(corner, scope):
    return {v: corner >> j & 1 for j, v in enumerate(scope)}


def minority_pin(holes, index):
    valid = [b for b in (0, 1) if sum(h >> index & 1 == b for h in holes) <= 1]
    if len(valid) != 1:
        raise ValueError("an occurrence high lacks its unique favorable pin")
    return valid[0]


@dataclass(frozen=True)
class Occurrence:
    x: int
    y: int
    z: int
    t: int
    flips: tuple
    literal: int


@dataclass
class ReadRing:
    old: tuple
    clauses: list
    fillers: list

    def extend(self, word, *, matched=False, schedule=None, allow_failed=False):
        if matched and schedule is not None:
            raise ValueError("choose supplied or constructed matching sites")
        native = {}
        selected = set() if schedule is None else set(schedule)
        for row, (scope, holes) in zip(self.clauses, self.fillers, strict=True):
            true = [i for i, a in enumerate(row) if word[abs(a.literal)] ^ (a.literal < 0)]
            if not true and not allow_failed:
                raise ValueError("the recovered parent word fails a clause")
            gap = None
            if matched:
                gap = next((i for i, a in enumerate(row) if word[abs(a.literal)] and any(k != i for k in true)), None)
                if gap is None:
                    raise ValueError("this clause has no available value-one break")
            elif schedule is not None:
                gap, = (i for i, a in enumerate(row) if a.z in selected)
            nominee = next((k for k in true if k != gap), true[0] if true else None)
            for i, a in enumerate(row):
                value = word[abs(a.literal)]
                native[a.x] = value ^ a.flips[0]
                native[a.y] = value ^ a.flips[1]
                native[a.z] = int(i == nominee) ^ a.flips[2]
                if matched:
                    if i == gap:
                        selected.update((a.z, a.t))
                    else:
                        selected.add(a.y if value else a.x)
            allowed = set(range(8)) - holes
            if matched or schedule is not None:
                spare, = selected.intersection(scope)
                k = scope.index(spare)
                b = minority_pin(holes, k)
                allowed = {v for v in allowed if v >> k & 1 == b}
            native.update(bits(min(allowed), scope))
        return native, selected


def read_ring(counts):
    totals, holes, _ = read_scopes(counts)
    signals, spares, nominations = {}, {}, {}
    for s, total in totals.items():
        if total != len(holes[s]):
            raise ValueError("the ring image requires distinct signed rows at each scope")
        if total != 2:
            continue
        a, b = sorted(holes[s])
        delta = a ^ b
        if delta == 7:
            nominations.update((v, s) for v in s)
        elif delta.bit_count() == 1:
            spare = s[delta.bit_length()-1]
            spares[spare] = s
            signals.update((v, (s, spare)) for v in s if v != spare)
        else:
            raise ValueError("an unrecognized two-row relation")
    active, filler = {}, {}
    for s, total in totals.items():
        if total != 3:
            continue
        nominees = [v for v in s if v in nominations]
        if all(v in spares for v in s):
            filler.update((v, s) for v in s)
        elif len(nominees) == 1 and all(v in signals or v in nominations for v in s):
            active[nominees[0]] = s
        else:
            raise ValueError("an unrecognized three-row relation")
    if active.keys() != nominations.keys() or filler.keys() != spares.keys():
        raise ValueError("the high scopes do not cover the local ring roles")

    # Each old clause sees its own filler through all three occurrence highs.
    clauses = sorted(set(nominations.values()))
    candidates = nx.Graph()
    candidates.add_nodes_from(clauses)
    for c in clauses:
        near = [{filler[signals[v][1]] for v in active[z] if v != z} for z in c]
        candidates.add_edges_from((c, f) for f in set.intersection(*near))
    pairing = nx.algorithms.bipartite.maximum_matching(candidates, top_nodes=clauses)
    if any(c not in pairing for c in clauses) or set(pairing[c] for c in clauses) != set(filler.values()):
        raise ValueError("the clause and filler scopes do not pair")

    occurrence = {}
    after = {}
    enter = {}
    for z, high in active.items():
        own = pairing[nominations[z]]
        ys = [v for v in high if v != z and filler[signals[v][1]] == own]
        if len(ys) != 1:
            raise ValueError("the two signal positions lack a unique following link")
        y, = ys
        x, = (v for v in high if v not in (y, z))
        t = signals[y][1]
        raw = (x, y, z)
        flips = tuple(minority_pin(holes[high], high.index(v)) ^ b for v, b in zip(raw, (0, 1, 0)))
        true_holes = {sum(((h >> high.index(v) & 1) ^ f) << k for k, (v, f) in enumerate(zip(raw, flips)))
                      for h in holes[high]}
        if true_holes not in ({1, 4, 5}, {1, 5, 7}):
            raise ValueError("the signal and nomination implications have different signs")
        occurrence[z] = x, y, t, flips, 1 if true_holes == {1, 4, 5} else -1
        after[signals[y][0]] = z
        enter[signals[x][0]] = z
    if after.keys() != enter.keys() or len(after) != len(active):
        raise ValueError("the printed links do not give a cycle cover of the occurrences")
    successor = {}
    for link, z in after.items():
        following = enter[link]
        if following == z:
            raise ValueError("an original site has only one occurrence")
        _, y, _, flips, _ = occurrence[z]
        x, _, _, next_flips, _ = occurrence[following]
        if any((h >> link.index(y) & 1) ^ flips[1] != 1 or
               (h >> link.index(x) & 1) ^ next_flips[0] != 0 for h in holes[link]):
            raise ValueError("a closing link disagrees with the directed ring")
        successor[z] = following
    parent = {}
    n = 0
    for z in sorted(successor):
        if z in parent:
            continue
        n += 1
        here = z
        while here not in parent:
            parent[here] = n
            here = successor[here]
        if here != z:
            raise ValueError("a signal trajectory does not close at its starting occurrence")
    recovered = []
    for c in clauses:
        row = []
        translated = set()
        for z in c:
            x, y, t, flips, sign = occurrence[z]
            row.append(Occurrence(x, y, z, t, flips, sign*parent[z]))
        for h in holes[c]:
            translated.add(sum(((h >> k & 1) ^ a.flips[2]) << k for k, a in enumerate(row)))
        if translated != {0, 7} or len({abs(a.literal) for a in row}) != 3:
            raise ValueError("the projected nomination clause is not a proper parent clause")
        recovered.append(tuple(row))
    old = tuple(tuple(a.literal for a in row) for row in recovered)
    return ReadRing(old, recovered, [(pairing[c], holes[pairing[c]]) for c in clauses])


def forced_head_word(rows):
    grouped = {}
    for row in rows:
        ordered = sorted(row, key=abs)
        scope = tuple(map(abs, ordered))
        grouped.setdefault(scope, []).append(sum((v < 0) << k for k, v in enumerate(ordered)))
    word = {}
    covered = set()
    exterior = []
    for scope, holes in grouped.items():
        if len(holes) == 1:
            exterior.append((scope, holes[0]))
            continue
        fixed = [j for j in range(3) if len({h >> j & 1 for h in holes}) == 1]
        if len(holes) != 4 or len(set(holes)) != 4 or len(fixed) != 1 or covered.intersection(scope):
            raise ValueError("the parent is outside the disjoint forced-head family")
        k = fixed[0]
        word[scope[k]] = 1 ^ (holes[0] >> k & 1)
        covered.update(scope)
    if Counter(v for s, _ in exterior for v in s) != Counter(covered):
        raise ValueError("the exterior clauses must partition the covered sites")
    for scope, hole in exterior:
        if not any(v in word and word[v] != (hole >> k & 1) for k, v in enumerate(scope)):
            # Prioritize free ones so that a positive matching break is retained when available.
            choices = [(1 ^ (hole >> k & 1), v) for k, v in enumerate(scope) if v not in word]
            if not choices:
                raise ValueError("a forced exterior clause is false")
            value, name = max(choices)
            word[name] = value
    return {v: word.get(v, 1) for v in covered}


def nested_head_word(counts):
    lifts = []
    while True:
        try:
            current = read_ring(counts)
        except ValueError:
            break
        lifts.append(current)
        counts = Counter(tuple(sorted(row, key=abs)) for row in current.old)
    word = forced_head_word(tuple(counts.elements()))
    for layer in reversed(lifts):
        word, _ = layer.extend(word)
    return word, len(lifts)


def native_ring_word(printed, *, matched=False):
    source, relations, original, counts = read_weighted_original(printed)
    if matched:
        layer = read_ring(counts)
        word, schedule = layer.extend(forced_head_word(layer.old), matched=True)
        details = schedule
    else:
        word, details = nested_head_word(counts)
    raw = {}
    for label, (_, witnesses) in zip(original.scope_choices(word, relations), relations, strict=True):
        raw.update(witnesses[label])
    return source.lift(raw), details
