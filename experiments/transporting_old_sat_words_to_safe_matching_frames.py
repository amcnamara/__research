"""Convert an arbitrary old SAT word into a signed frame whose default matcher costs no more."""

from collections import Counter, defaultdict
from dataclasses import dataclass

from binary_low_services_on_numbered_sat import BinaryLowSource
from independent_separating_parities_for_two_scope_sat import read_scopes
from matched_components_at_the_clause_cutoff import maximum_matching
from reframing_safe_matching_on_two_signed_sat_regions import ordered_signed_names, signed_rows


@dataclass
class TransportedFrame:
    names: dict
    legalized: dict
    initial_word: dict
    default_word: dict
    compatible_size: int
    maximum_size: int
    repairs: int
    private_augmentations: int
    ownership_transfers: int
    high_changes: int


def augmenting_path(target, matched):
    """One augmenting component of the symmetric difference with a maximum matching."""
    owner = {low: slot for slot, low in matched.items()}
    for root in sorted(target.keys()-matched.keys()):
        slot = root
        path = []
        while slot in target:
            low = target[slot]
            path.append((slot, low))
            if low not in owner:
                return path
            slot = owner[low]
    raise ArithmeticError("two matchings of different sizes have no augmenting component")


class FrameTransport:
    def __init__(self, counts):
        self.source = BinaryLowSource(counts)
        totals, self.holes, incident = read_scopes(counts)
        for scope in totals:
            peers = set.union(*(incident[v] for v in scope)) - {scope}
            if len(peers) != 3:
                raise ValueError("expected a simple cubic low-high scope graph")
        self.ports = defaultdict(dict)
        self.preferred = {}
        self.choices = {}
        for low, ends in self.source.ends.items():
            slots = {}
            for h, port in ends:
                site = h[port.bit_length()-1]
                self.ports[h][low] = port
                self.preferred[site] = int(bool(self.source.highs[h].witnesses[port] & port))
                for j, allowed in enumerate(self.source.highs[h].slots):
                    if port & allowed:
                        slots[h, j] = port
            self.choices[low] = slots
        _, self.target = maximum_matching(self.source.lows, self.choices)
        self.sites = set(incident)

    def serves(self, word, h, low):
        site = h[self.ports[h][low].bit_length()-1]
        return word[site] == self.preferred[site]

    def passing_lows(self, word):
        return {low for low, ends in self.source.ends.items() if any(self.serves(word, h, low) for h, _ in ends)}

    def legalize(self, seed):
        if seed.keys() != self.sites or any(bit not in (0, 1) for bit in seed.values()):
            raise ValueError("expected one old bit per signed source site")
        word = dict(seed)
        repairs = 0
        for h in self.source.highs:
            corner = sum(word[v] << j for j, v in enumerate(h))
            if corner in self.holes[h]:
                j = next(i for i in range(3) if corner ^ (1 << i) not in self.holes[h])
                word[h[j]] ^= 1
                repairs += 1
        return word, repairs

    def private_low(self, word, h, occupied):
        for low in self.ports[h]:
            if low in occupied or not self.serves(word, h, low):
                continue
            if all(k == h or not self.serves(word, k, low) for k, _ in self.source.ends[low]):
                return low
        return None

    def fit_one_more(self, matched, h, low):
        local = {c for slot, c in matched.items() if slot[0] == h}
        local.add(low)
        choices = {c: [slot for slot in self.choices[c] if slot[0] == h] for c in sorted(local)}
        _, replacement = maximum_matching(choices, choices)
        if len(replacement) != len(local):
            raise ArithmeticError("the currently served private port cannot augment this high")
        for slot in tuple(matched):
            if slot[0] == h:
                del matched[slot]
        matched.update(replacement)

    def from_word(self, seed):
        word, repairs = self.legalize(seed)
        legalized = dict(word)
        possible = {low: [s for s in slots if self.serves(word, s[0], low)]
                    for low, slots in self.choices.items()}
        _, matched = maximum_matching(self.source.lows, possible)
        compatible_size = len(matched)
        private = transfers = retuned = 0
        while len(matched) < len(self.target):
            old_size = len(matched)
            owner = {c: s for s, c in matched.items()}
            for slot, low in augmenting_path(self.target, matched):
                h = slot[0]
                single = self.private_low(word, h, owner)
                if single is not None:
                    self.fit_one_more(matched, h, single)
                    private += 1
                    break
                if not self.serves(word, h, low):
                    demand = self.ports[h][low]
                    for held, c in matched.items():
                        if held[0] == h:
                            demand |= self.ports[h][c]
                    corner = self.source.highs[h].witnesses[demand]
                    word.update((v, (corner >> j) & 1) for j, v in enumerate(h))
                    retuned += 1
                if low in owner:
                    del matched[owner[low]]
                matched[slot] = low
                owner[low] = slot
                transfers += 1
            if len(matched) != old_size+1:
                raise ArithmeticError("the augmentation must increase the matching once")
        if not self.passing_lows(legalized) <= self.passing_lows(word):
            raise ArithmeticError("retuning lost a previously satisfied binary low")
        first = {c: h[self.ports[h][c].bit_length()-1] for (h, _), c in matched.items()}
        names = ordered_signed_names(self.source.lows, first, word)
        renamed = BinaryLowSource(signed_rows(self.source.counts, names))
        initial = renamed.match({})
        if any(initial.values()):
            raise ArithmeticError("the computed frame failed to force zero as the first corner")
        default = renamed.fit().word
        final = {v: default[abs(w)] ^ (w < 0) for v, w in names.items()}
        if self.source.cost(final) > self.source.cost(word) or self.source.cost(word) > self.source.cost(seed):
            raise ArithmeticError("the original matcher increased the old loss")
        return TransportedFrame(names, legalized, word, final, compatible_size, len(matched),
                                repairs, private, transfers, retuned)
