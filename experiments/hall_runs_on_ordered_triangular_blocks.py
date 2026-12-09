"""Check connected families of Hall inputs and compile a joint positive-permission selector."""

from collections import defaultdict
from functools import cache

from check_nine_constant_runs_for_a_side_four_hall_witness import children
from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def submasks(mask):
    current = mask
    while True:
        yield current
        if current == 0:
            break
        current = (current-1) & mask


def components(graphs):
    remaining = set(graphs)
    parts = []
    while remaining:
        stack = [remaining.pop()]
        group = []
        while stack:
            g = stack.pop()
            group.append(g)
            for e in range(16):
                h = g ^ (1 << e)
                if h in remaining:
                    stack.append(h)
                    remaining.remove(h)
        parts.append(tuple(sorted(group)))
    return sorted(parts, key=lambda group: (-len(group), group))


class FamilyGame:
    """An absent reported word pays one run on every member of a lower-price family."""

    def __init__(self, prices, menus):
        self.prices, self.menus = prices, menus

    def common(self, group):
        return set.intersection(*(set(self.menus[g]) for g in group))

    @cache
    def strategy(self, group):
        price = self.prices[group[0]]
        words = self.common(group)
        if not words:
            return {}
        if price <= 1:
            return None
        below = set()
        for g in sorted(group, key=int.bit_count, reverse=True):
            if g not in below:
                below.update(submasks(g))
        next_level = [g for g in below if self.prices[g] == price-1]
        result = {}
        for word in sorted(words):
            blocks = components(g for g in next_level if word not in self.menus[g])
            for block in blocks:
                if self.strategy(block) is not None:
                    result[word] = block
                    break
            else:
                return None
        return result

    def verify(self, root):
        """Recheck every transition of the selected certificate on named raw masks."""
        seen = set()
        agenda = [(root,)]
        labels = transitions = terminals = 0
        while agenda:
            group = agenda.pop()
            if group in seen:
                continue
            seen.add(group)
            price = self.prices[group[0]]
            assert price > 0 and all(self.prices[g] == price for g in group)
            assert components(group) == [group]
            moves = self.strategy(group)
            assert moves is not None and set(moves) == self.common(group)
            terminals += int(not moves)
            labels += len(group)
            for word, lower in moves.items():
                transitions += 1
                for h in lower:
                    assert self.prices[h] == price-1 and word not in self.menus[h]
                    assert any(not h & ~g for g in group)
                agenda.append(lower)
        return len(seen), labels, transitions, terminals


def local_starts(circuit, inputs, allowed, selected, rank):
    """Build positive predicates for the starts of the signed side-four rank classes."""
    top = rank[allowed]

    @cache
    def includes(mask):
        if not mask:
            return circuit.one
        edge = mask & -mask
        return circuit.both(includes(mask ^ edge), inputs[edge.bit_length()-1])

    starts = [defaultdict(list) for _ in range(top+1)]
    for g in submasks(allowed):
        k = rank[g]
        if k and all(rank[h] < k for h in children(g)):
            starts[k][selected[g]].append(includes(g))
    per_level = [{w: circuit.fold(14, wires, 0) for w, wires in rows.items()} for rows in starts[1:]]
    thresholds = [circuit.fold(14, words.values(), 0) for words in per_level]
    return thresholds, per_level


def compile_blocks(allowed, selected, rank):
    """One rank-sum inversion decoder restores a clique, or zero, on the complete block host."""
    circuit = GateList(sum(mask.bit_count() for mask in allowed))
    cursor = 0
    tails, block_starts = [], []
    for mask in allowed:
        raw = [circuit.zero]*16
        for e in set_bits(mask):
            raw[e] = cursor
            cursor += 1
        thresholds, starts = local_starts(circuit, raw, mask, selected, rank)
        tails.extend(thresholds)
        block_starts.append(starts)
    counts, tape = sorted_counts(circuit, tails)
    flags = layer_flags(circuit, counts, list(range(len(tails)+1)))
    lower = []
    cumulative = circuit.zero
    for flag in flags[:-1]:
        cumulative = circuit.either(cumulative, flag)
        lower.append(cumulative)
    missing = invert_sort(circuit, tape, lower)

    cursor = 0
    clear = circuit.one
    picks = []
    local_words = []
    for starts in block_starts:
        k = len(starts)
        picks.append(circuit.both(clear, tails[cursor]))
        clear = circuit.both(clear, missing[cursor])
        reports = defaultdict(list)
        for i, entries in enumerate(starts):
            after = circuit.one if i+1 == k else missing[cursor+i+1]
            local_level = circuit.both(tails[cursor+i], after)
            for word, present in entries.items():
                reports[word].append(circuit.both(local_level, present))
        chosen = {word: circuit.fold(14, wires, 0) for word, wires in reports.items()}
        local_words.append([circuit.fold(14, (wire for w, wire in chosen.items() if w >> j & 1), 0)
                            for j in range(8)])
        cursor += k
    left, right = [], []
    for i, words in enumerate(local_words):
        earlier = circuit.fold(14, picks[:i], 0)
        later = circuit.fold(14, picks[i+1:], 0)
        left.extend(circuit.either(earlier, circuit.both(picks[i], w)) for w in words[:4])
        right.extend(circuit.either(later, circuit.both(picks[i], w)) for w in words[4:])
    return circuit, left+right
