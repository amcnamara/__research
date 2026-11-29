"""Paired occurrence counts and their labelled transitions on the original split expander."""

from collections import Counter
from dataclasses import dataclass

from split_core_passage_transcript import loss_at, row_test


class PairedCoreTopology:
    def __init__(self, model, k):
        if model.work_count != 16*k or model.clones != 48*k:
            raise ValueError("expected the four-lane split template")
        self.k = k
        self.width = [7]*k + [6]*k
        self.names = []
        self.position = {}
        for i, width in enumerate(self.width):
            old_names = [2*i+1, 2*i+2]
            if i < k:
                old_names.extend(range(4*k+3*i+1, 4*k+3*i+4))
            names = tuple(v for old in old_names for v in model.fibers[old])
            if len(names) != (36 if i < k else 12) or any(len(model.fibers[j]) != width for j in old_names[:2]):
                raise ValueError("unexpected length of a printed occurrence fiber")
            self.names.append(names)
            self.position.update((v, (i, p)) for p, v in enumerate(names))
        self.local = [[] for _ in self.width]
        self.outgoing = [[] for _ in self.width]
        self.owned = [[] for _ in self.width]
        self.incoming = {}
        self.receivers = {}
        for index, row in enumerate(model.effective):
            i, tail = self.position[abs(row[0])]
            locations = [self.position[abs(v)] for v in row]
            self.owned[i].append(index)
            if all(s == i for s, _ in locations):
                packet = tuple(p+1 if v > 0 else -p-1 for v, (_, p) in zip(row, locations))
                self.local[i].append((packet, row_test(packet)))
                continue
            dest, slot = locations[1]
            if (len(row) != 3 or not (row[0] < 0 < min(row[1:])) or dest == i
                    or locations[2] != (dest, slot + self.width[dest]) or slot >= self.width[dest]):
                raise ValueError("unexpected outgoing native clause")
            self.outgoing[i].append((tail, dest, slot))
            if (dest, slot) in self.incoming:
                raise ValueError("an inlet slot has two donor rows")
            self.incoming[dest, slot] = i, tail
            self.receivers.setdefault((i, tail % self.width[i]), []).append((dest, slot))
        if (any(len(rows) != (48 if i < k else 16) for i, rows in enumerate(self.owned))
                or any(len(rows) != 4 for rows in self.outgoing)
                or any(len(rows) != 2 for rows in self.receivers.values())):
            raise ValueError("unexpected number of internal rows or arc ports")

    def unpack(self, word):
        if len(word) < 48*self.k or any(v not in (0, 1) for v in word[:48*self.k]):
            raise ValueError("expected a Boolean word on all occurrences")
        return [sum(word[v-1] << j for j, v in enumerate(names)) for names in self.names]

    def counts(self, site, local):
        width = self.width[site]
        return tuple(((local >> j) & 1) + ((local >> (j+width)) & 1) for j in range(width))

    def local_loss(self, site, local, counts):
        internal = loss_at((test for _, test in self.local[site]), local)
        return internal + sum(((local >> tail) & 1) * (counts[dest][j] == 0)
                              for tail, dest, j in self.outgoing[site])

    def extremal_rates(self, counts, site, slot, *, upper=False):
        """Sharp birth and death rates, in thirds, for the chosen coordinatewise comparison."""
        row = counts[site]
        here = row[slot]
        prev, nxt = row[slot-1], row[(slot+1) % len(row)]
        birth_min, birth_max = max(0, prev-here), min(prev, 2-here)
        death_min, death_max = max(0, here-nxt), min(here, 2-nxt)
        if (site, slot) in self.incoming:
            src, tail = self.incoming[site, slot]
            donor = counts[src][tail % self.width[src]]
            birth_min += 2 * (here == 0 and donor == 2)
            birth_max += 2 * (here == 0 and donor > 0)
        elif (site, slot) in self.receivers:
            empty = sum(counts[dest][j] == 0 for dest, j in self.receivers[site, slot])
            death_min += max(0, here+empty-2)
            death_max += min(here, empty)
        else:
            if site >= self.k or slot != 0:
                raise ValueError("unrecognized core position")
            death_max += here
        return (birth_max, death_min) if upper else (birth_min, death_max)


@dataclass
class WindowEvents:
    """Site sets measured on a true marked trajectory, including distinct local lane events."""
    clear: set
    first_double: set
    single_sender: set

    @classmethod
    def begin(cls, counts):
        return cls({i for i, row in enumerate(counts) if not any(row)}, set(), set())

    def record(self, topology, before, after, flipped_site, slot):
        if flipped_site is None:
            return
        i = flipped_site
        if not any(after[i]):
            self.clear.add(i)
        if 2 not in before[i] and 2 in after[i]:
            if before[i][slot-1] != 1 or before[i][slot] != 1:
                raise AssertionError("a first double requires adjacent oppositely labelled singletons")
            self.first_double.add(i)
        if not any(before[i]) and any(after[i]):
            src, tail = topology.incoming[i, slot]
            sender = before[src][tail % topology.width[src]]
            if sender not in (1, 2):
                raise AssertionError("an empty site must receive a real incoming core one")
            if sender == 1:
                self.single_sender.add(i)


def occupation_bounds(topology, first, second, final_counts):
    """Exact deterministic upper bounds from two consecutive marked windows on the actual walk."""
    sites = set(range(2*topology.k))
    possible_doubles = (sites - first.clear) | first.first_double | second.first_double
    reached = {dest for src in possible_doubles for _, dest, _ in topology.outgoing[src]}
    allowed = (sites - second.clear) | second.single_sender | reached
    observed = {i for i, row in enumerate(final_counts) if any(row)}
    if not observed <= allowed:
        raise AssertionError("an active site has no allowed donor or recent activation")
    return Counter("P" if i < topology.k else "Q" for i in allowed)
