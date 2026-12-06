"""Decode a given Boolean word on a genuine anonymous fifteen-copy regular 3DM print."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import permutations

from networkx.utils import UnionFind

from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import block_word
from inverting_the_fifteen_copy_fixed_phase_matching_print import recovered_print


PAIRS = tuple(permutations(range(3), 2))


def bank_vote(bits):
    # The selected position uses the second color. Its positive and negative
    # demands leave the two sites of the third color free. Invalid banks vote zero.
    return int(any(all(bits[i] for i, pair in enumerate(PAIRS) if pair[1] == level)
                   and not any(bits[i] for i, pair in enumerate(PAIRS) if pair[1] == (level+1) % 3)
                   for level in range(3)))


@dataclass
class DecodedSelection:
    selected: dict
    charges: dict
    incoming_loss: int
    failed_work_rows: int
    failed_blocks: int
    copy_faults: tuple


class MatchingWordReader:
    def __init__(self, received):
        self.rows = tuple(tuple(row) for row in received)
        self.chart = chart = recovered_print(self.rows)
        copies = UnionFind()
        private_owner = {}
        banks = defaultdict(lambda: defaultdict(set))
        for element, level, mapping in chart.pieces:
            scope = chart.scopes[element]
            arity = len(scope)
            begin, end = 3**arity, 3**arity + 12*arity
            root = mapping[0]
            copies.union(root, *mapping[begin:end])
            for name in (*mapping[:begin], *mapping[end:]):
                if name in private_owner:
                    raise ValueError("two work blocks own one private site")
                private_owner[name] = root, element
            for j, variable in enumerate(scope):
                i = begin + 12*j
                banks[root][variable].update((mapping[i:i+6], mapping[i+6:i+12]))

        self.copy_of_root = {root: copies[root] for root in banks}
        self.banks = defaultdict(lambda: defaultdict(set))
        component_elements = defaultdict(set)
        for root, element in set(private_owner.values()):
            copy = copies[root]
            component_elements[copy].add(element)
            for variable, sides in banks[root].items():
                self.banks[copy][variable].update(sides)
        self.groups = defaultdict(list)
        for copy, elements in component_elements.items():
            self.groups[frozenset(elements)].append(copy)
            if any(len(sides) != 3 for sides in self.banks[copy].values()):
                raise ValueError("a copied matching triple must have three six-site banks")
        if any(len(group) != 15 for group in self.groups.values()):
            raise ValueError("a connected matching component must have fifteen copies")

        self.row_owner = []
        for row in self.rows:
            names = [abs(lit) for lit in row]
            owners = {private_owner[name] for name in names if name in private_owner}
            if len(owners) == 1:
                root, element = owners.pop()
                self.row_owner.append((copies[root], element))
            else:
                self.row_owner.append(None)  # A padding transversal has zero or three private owners.

    def realize_copy_selections(self, selections):
        """Extend one complete source selection per recovered copy, with unrestricted padding cost."""
        if selections.keys() != self.banks.keys():
            raise ValueError("expected one selection on every recovered compact copy")
        for group, choices in selections.items():
            if choices.keys() != self.banks[group].keys() or any(b not in (0, 1) for b in choices.values()):
                raise ValueError("expected one selection bit per recovered triple of the component")
        normalized = {}
        for element, level, mapping in self.chart.pieces:
            chosen = selections[self.copy_of_root[mapping[0]]]
            roles = tuple(chosen[v] for v in self.chart.scopes[element])
            bits, _ = block_word(roles, level)
            for name, bit in zip(mapping, bits, strict=True):
                if normalized.setdefault(name, bit) != bit:
                    raise ValueError("two owners disagree on their shared bank")
        return {name: bit ^ self.chart.gauge[name] for name, bit in normalized.items()}

    def decode(self, word):
        if self.chart.gauge.keys() != word.keys() or any(bit not in (0, 1) for bit in word.values()):
            raise ValueError("expected one Boolean value for every received regular site")
        failed = {}
        losses = work_losses = 0
        for index, (row, owner) in enumerate(zip(self.rows, self.row_owner, strict=True), 1):
            if any(word[abs(lit)] == (lit > 0) for lit in row):
                continue
            losses += 1
            if owner is not None:
                work_losses += 1
                failed.setdefault(owner, index)
        result, charges, profiles = {}, {}, []
        for elements, group in self.groups.items():
            candidates = []
            for copy in group:
                chosen = {}
                for variable, sides in self.banks[copy].items():
                    votes = [bank_vote(tuple(word[x] ^ self.chart.gauge[x] for x in bank))
                             for bank in sides]
                    chosen[variable] = int(sum(votes) >= 2)
                bad = sorted(e for e in elements if sum(chosen[v] for v in self.chart.scopes[e]) != 1)
                rows = [failed[copy, e] for e in bad]
                candidates.append((bad, chosen, rows, copy))
            bad, chosen, _, _ = min(candidates, key=lambda x: (len(x[0]), x[3]))
            result.update(chosen)
            for j, element in enumerate(bad):
                charges[element] = tuple(rows[j] for _, _, rows, _ in candidates)
            profiles.append(tuple((copy, tuple(faults)) for faults, _, _, copy in candidates))
        used = [index for rows in charges.values() for index in rows]
        assert len(used) == len(set(used)) == 15*len(charges) <= len(failed) <= work_losses <= losses
        return DecodedSelection(result, charges, losses, work_losses, len(failed), tuple(profiles))
