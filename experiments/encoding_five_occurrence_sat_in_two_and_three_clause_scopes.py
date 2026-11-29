"""A proper exact-five print with exactly two clause scopes at every site."""

from collections import defaultdict
from dataclasses import dataclass


def literal_row(scope, hole):
    return tuple(-v if hole >> j & 1 else v for j, v in enumerate(scope))


@dataclass
class RingEncoding:
    old: tuple
    rows: tuple
    rings: dict

    @staticmethod
    def sites(occurrence):
        return tuple(range(4*occurrence+1, 4*occurrence+5))

    def extend(self, old_word):
        word = {}
        for j, row in enumerate(self.old):
            true = [k for k, literal in enumerate(row) if old_word[abs(literal)] ^ (literal < 0)]
            nominee = true[0] if true else None
            for k, literal in enumerate(row):
                x, y, z, t = self.sites(3*j+k)
                word[x] = word[y] = old_word[abs(literal)]
                word[z] = int(k == nominee)
                word[t] = 0
        return word

    def decode(self, word):
        nominations = defaultdict(list)
        for j, row in enumerate(self.old):
            for k, literal in enumerate(row):
                if word[self.sites(3*j+k)[2]]:
                    nominations[abs(literal)].append(int(literal > 0))
                    break
        decoded = {}
        for variable, ring in self.rings.items():
            signals = {word[v] for i in ring for v in self.sites(i)[:2]}
            if len(signals) == 1:
                decoded[variable] = signals.pop()
            else:
                votes = nominations[variable]
                decoded[variable] = int(2*sum(votes) > len(votes))
        return decoded


def encode(clauses, *, occurrence_orders=None):
    old = tuple(tuple(row) for row in clauses)
    rings = defaultdict(list)
    out = []
    for j, row in enumerate(old):
        if len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row:
            raise ValueError("expected proper ternary source clauses")
        z_sites, t_sites = [], []
        for k, literal in enumerate(row):
            i = 3*j+k
            rings[abs(literal)].append(i)
            x, y, z, t = RingEncoding.sites(i)
            z_sites.append(z)
            t_sites.append(t)
            for corner in range(8):
                a, b, nominate = (corner >> p & 1 for p in range(3))
                wrong = not b if literal > 0 else a
                if (a and not b) or (nominate and wrong):
                    out.append(literal_row((x, y, z), corner))
        out.extend(literal_row(z_sites, h) for h in (0, 7))
        out.extend(literal_row(t_sites, h) for h in (1, 3, 5))
    if occurrence_orders is not None:
        if occurrence_orders.keys() != rings.keys():
            raise ValueError("supply one cycle for every original variable")
        for v, occurrences in rings.items():
            cycle = list(occurrence_orders[v])
            if sorted(cycle) != occurrences:
                raise ValueError("a variable cycle must permute its own occurrence names")
            rings[v] = cycle
    for ring in rings.values():
        if len(ring) < 2:
            raise ValueError("simple scope incidence requires at least two occurrences per old variable")
        for i, successor in zip(ring, ring[1:] + ring[:1]):
            _, y, _, t = RingEncoding.sites(i)
            after = RingEncoding.sites(successor)[0]
            out.extend(literal_row((y, after, t), h) for h in (1, 5))
    return RingEncoding(old, tuple(out), dict(rings))
