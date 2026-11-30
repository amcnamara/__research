"""Realize ten pairwise oppositions as positive banks on two allowed seven-point domains."""

from dataclasses import dataclass
from itertools import combinations, product
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples
from connected_five_clause_folded_sat_fixture import encode_frames, numbered_rows
from retained_folded_cycles_with_incompatible_sat_banks import left_bit, points, support


EDGES = tuple(combinations(range(5), 2))
POSITIONS = tuple(zip((0, 0, 1, 1, 0, 1, 1, 2, 2, 2),
                      (0, 1, 1, 2, 2, 2, 1, 1, 2, 0), strict=True))
DOMAIN = support((7, 7))


def clique_masks():
    """At each allowed right label, satisfy all edges forced by the two selected left bits."""
    masks = [0]*5
    for z in points((7, 7)):
        active = [edge for edge, axes in zip(EDGES, POSITIONS, strict=True) if left_bit(z, axes, 7) == 0]
        if z in (0, 1, 2, 3):
            assert not active
            bits = tuple((v >> z) & 1 for v in range(5))
        else:
            bits = next(x for x in product((0, 1), repeat=5) if all(x[a] != x[b] for a, b in active))
        for v, bit in enumerate(bits):
            masks[v] |= bit << z
    assert len({min(m, m ^ DOMAIN) for m in masks}) == 5
    return tuple(masks)


def old_host_and_pair_words():
    """Two disjoint negative clauses. An honest old word extends each pair of positive requests."""
    scopes = tuple(tuple(v+1 for v in row) for row in transversal_triples())
    first = scopes[0]
    second = next(row for row in scopes if set(first).isdisjoint(row))
    old = tuple(tuple(-v for v in r) if r in (first, second) else r for r in scopes)
    extensions = {}
    for e, f in combinations(range(len(EDGES)), 2):
        zeros = {r[next(j for j in range(3) if j not in (POSITIONS[e][i], POSITIONS[f][i]))]
                 for i, r in enumerate((first, second))}
        word = {v: int(v not in zeros) for row in scopes for v in row}
        assert all(any(word[abs(v)] ^ (v < 0) for v in row) for row in old)
        x, y = (sum(word[v] << j for j, v in enumerate(row)) for row in (first, second))
        point = 8*x+y
        assert point in points((7, 7)) and left_bit(point, POSITIONS[e], 7) == left_bit(point, POSITIONS[f], 7) == 0
        extensions[e, f] = point
    return old, extensions


@dataclass
class CliquePacket:
    rows: tuple
    checks: int
    right_labels: dict
    pivot_questions: dict

    def honest_word(self, point, flip=0):
        word = {v: ((mask >> point) & 1) ^ gauge ^ flip
                for v, (mask, gauge) in self.right_labels.items()}
        word.update({p: left_bit(point, axes, 7) for p, axes in self.pivot_questions.items()})
        return word


def clique_packet(*, four=0, five=0, copies=2, seed=104729):
    """Glue the two optional families at the first vertex of their first clique."""
    if any(type(w) is not int or w < 0 for w in (four, five)) or not (four or five):
        raise ValueError("expected nonnegative integer multiplicities and at least one clique family")
    if type(copies) is not int or copies < 1:
        raise ValueError("expected a positive copy count")
    rng = Random(seed)
    masks = clique_masks()
    frames = []
    used = set()
    checks = 0
    families = [(n, weight) for n, weight in ((4,four),(5,five)) if weight]
    rosters = [(edge, xy, 200*j, weight) for j,(n,weight) in enumerate(families)
               for edge,xy in zip(EDGES,POSITIONS,strict=True) if edge[1] < n]
    for (a, b), axes, offset, weight in rosters:
        optional = [z for z in points((7, 7)) if left_bit(z, axes, 7) == 0]
        frame = []
        for slot in range(30):
            if slot < 15:
                values = masks[a], masks[b]
                # Only index zero is shared between the two families.
                indices = tuple(0 if 5*slot+v == 0 else offset+5*slot+v for v in (a,b))
            else:
                indices = offset+80+2*(slot-15), offset+81+2*(slot-15)
                while True:
                    x = rng.getrandbits(64) & DOMAIN
                    values = x, x ^ DOMAIN ^ (1 << rng.choice(optional))
                    if all((min(m, m ^ DOMAIN), i) not in used for m, i in zip(values, indices, strict=True)):
                        break
            diff = values[0] ^ values[1]
            assert diff not in (0, DOMAIN)
            for z in points((7, 7)):
                assert left_bit(z, axes, 7) != int(slot >= 15) or (diff >> z) & 1
                checks += 1
            reverse = rng.getrandbits(1)
            for m, i in zip(values, indices, strict=True):
                fold = min(m, m ^ DOMAIN)
                frame.append(((0, fold, i), -1 if reverse ^ (m != fold) else 1))
                used.add((fold, i))
        assert len({key[2] for key, _ in frame}) == 60
        frames.append((frame, weight))
    encoded = encode_frames(frames, seed)
    raw = tuple(numbered_rows(encoded, copies))
    right_labels = {}
    for (frame, _), (terms, _) in zip(frames, encoded[::2], strict=True):
        for ((_, mask, _), sign), lit in zip(frame, terms, strict=True):
            reading = mask, (sign < 0) ^ (lit < 0)
            assert right_labels.setdefault(abs(lit), reading) == reading
    questions = [xy for _,xy,_,weight in rosters for _ in range(2*copies*weight)]
    pivot_questions = {abs(raw[30*i][0]): xy for i, xy in enumerate(questions)}
    return CliquePacket(raw, checks, right_labels, pivot_questions)
