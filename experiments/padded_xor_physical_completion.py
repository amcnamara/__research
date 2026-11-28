"""Decode the physical SAT body at an old word, with optional attached XOR padding."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction

from known_parent_xor_gas import BITS, DispersedRing, Group
from physical_cycle_wall_locations import packet
from physical_xor_parent_law import DecodedGateBody, ParentStage, decode_gate_body


@dataclass(frozen=True)
class FixedClause(Group):
    first: int = 0
    tail: int = 0

    def controls(self, tau, word):
        return packet(tau[self.sites[0]], word[0], self.first, self.tail)


def _old_clause(rows, positions, gate, selector, first_id, selector_index, old_word, repeat):
    """Recover the signed head from its forbidden triples and retain each printed slot."""
    heads = {}
    tails = set()
    for j in positions:
        row = rows[j]
        if -selector in row:
            heads[int(-first_id in row)] = int(-gate in row)
        elif selector not in row:
            if -gate not in row or any(abs(v) not in old_word for v in row if v != -gate):
                raise ValueError("a clamped clause tail must read only its gate and old literals")
            tails.add(tuple(sorted(v for v in row if v != -gate)))
    if set(heads) != {0, 1} or heads[0] == heads[1] or len(tails) != 1:
        raise ValueError("incomplete clamped clause truth table")
    tail = int(any(old_word[abs(v)] == (v > 0) for v in tails.pop()))
    group = FixedClause("clause", (selector_index[selector],), ((0,), (1,)),
                        first=heads[old_word[first_id]], tail=tail)
    slots = {}
    for j in positions:
        row = rows[j]
        slot = 4
        if selector in row or -selector in row:
            tv = int(-selector in row)
            guard = 1-heads[int(-first_id in row)]
            if int(-gate in row) != 1-(tv & guard):
                raise ValueError("incorrect forbidden clamped gate value")
            slot = 2*tv+guard
        slots[j] = slot
    if Counter(slots.values()) != {s: repeat for s in range(5)}:
        raise ValueError("inconsistent clamped clause repetitions")
    return group, slots


def _bare_selectors(rows, selectors, repeat):
    """Retain the equality directions, private rewards and probe on the unpadded image."""
    index = {v: j for j, v in enumerate(selectors)}
    groups, names, letters = [], [], []
    rewards = {}
    probes = 0
    for row in rows:
        g = len(groups)
        if len(row) == 1 and row[0] in index:
            groups.append(Group("probe", (index[row[0]],), ((),)))
            names.append(())
            probes += 1
        else:
            neg, pos = sorted(row)
            if neg >= 0 or pos not in index:
                raise ValueError("unrecognized selector or reward row")
            if -neg in index:
                groups.append(Group("equality", (index[-neg], index[pos]), ((),)))
                names.append(())
            elif -neg in rewards:
                g = rewards[-neg]
                if groups[g].sites != (index[pos],):
                    raise ValueError("one reward reads different selectors")
            else:
                rewards[-neg] = g
                groups.append(Group("reward", (index[pos],), ((0,), (1,))))
                names.append((-neg,))
        letters.append((g, 0))
    counts = Counter(g for g, _ in letters)
    if (probes != 1 or Counter(groups[g].sites[0] for g in rewards.values()) != Counter(index.values())
            or any(counts[g] != repeat for g in rewards.values())):
        raise ValueError("incomplete selector rewards or probe")
    return groups, [()] * len(groups), names, letters


def decode_clamped_body(clauses, old_word, spacer, demand_after, new_parent_pins=None, demand_step=None):
    """Return a named conditional sampler and counter for the printed cyclic private rows.

    old_word maps all original raw identifiers to bits. The padding may be absent.
    Its internal and crossing outputs and all private auxiliaries are initially free.
    Additional new input pins are optional. Positions are zero-based.
    """
    rows = tuple(map(tuple, clauses))
    old_word = dict(old_word)
    pins = dict(new_parent_pins or ())
    if not old_word or any(v <= 0 or b not in BITS for v, b in old_word.items()):
        raise ValueError("supply the original raw identifiers and their Boolean values")
    if old_word.keys() & pins.keys():
        raise ValueError("additional input pins must belong to the new padding")
    binaries = {tuple(sorted(row)) for row in rows if len(row) == 2}
    selectors = sorted({abs(v) for a, b in binaries if a < 0 < b and (-b, -a) in binaries for v in (a, b)})
    index = {v: j for j, v in enumerate(selectors)}
    guard_scopes = {}
    pin_rows = {}
    for j, row in enumerate(rows):
        if len(row) == 2:
            neg, pos = sorted(row)
            if -neg in old_word and pos in index:
                pin_rows[j] = (-neg, pos)
        elif len(row) == 3:
            ids = {abs(v) for v in row}
            sites, fixed = ids & index.keys(), ids & old_word.keys()
            if sites and fixed:
                t, = sites
                x, = fixed
                g, = ids-{t, x}
                if guard_scopes.setdefault(g, (t, x)) != (t, x):
                    raise ValueError("inconsistent old gate scope")
    pin_counts = Counter(x for x, _ in pin_rows.values())
    if pin_counts.keys() != old_word.keys() or len(set(pin_counts.values())) != 1:
        raise ValueError("every old variable must have the printed pin multiplicity")
    repeat, = set(pin_counts.values())
    locations = defaultdict(list)
    old_positions, attachment = set(), set()
    for j, row in enumerate(rows):
        ids = {abs(v) for v in row}
        gates = ids & guard_scopes.keys()
        if gates:
            g, = gates
            locations[g].append(j)
            old_positions.add(j)
        elif len(row) == 3 and not ids & index.keys():
            attachment.update(ids & old_word.keys())
    if len(attachment) > 1:
        raise ValueError("the padding uses a single old attachment")
    detached = {j for j, (x, _) in pin_rows.items() if x not in attachment}
    kept = [j for j in range(len(rows)) if j not in old_positions and j not in detached]
    skeleton = [rows[j] for j in kept]
    if attachment:
        given = {**pins, **{x: old_word[x] for x in attachment}}
        decoded = decode_gate_body(skeleton, spacer, 0, given, demand_step)
        if decoded.selector_ids != tuple(selectors):
            raise ValueError("the complete selector square must survive the projection")
        groups, reads = list(decoded.stage.base.groups), list(decoded.stage.reads)
        names, ordered = list(decoded.work_ids), decoded.stage.base.letters
        parents = list(decoded.parent_ids)
    else:
        if pins:
            raise ValueError("an unpadded body has no new inputs")
        groups, reads, names, ordered = _bare_selectors(skeleton, selectors, repeat)
        parents = []
    letters = dict(zip(kept, ordered))
    parents.extend(sorted(old_word.keys()-attachment))
    pid = {x: i for i, x in enumerate(parents)}
    for j in sorted(detached):
        x, t = pin_rows[j]
        letters[j] = (len(groups), 0)
        groups.append(Group("parent", (index[t],), ((),), (0,)))
        reads.append((pid[x],))
        names.append(())
    for gate, (t, x) in sorted(guard_scopes.items()):
        group, slots = _old_clause(rows, locations[gate], gate, t, x, index, old_word, repeat)
        for j, slot in slots.items():
            letters[j] = (len(groups), slot)
        groups.append(group)
        reads.append(())
        names.append((gate,))
    ring = DispersedRing(len(selectors), groups, [letters[j] for j in range(len(rows))],
                         demand_after, spacer, Fraction(2559, 2560)**repeat, demand_step)
    fixed = {pid[x]: b for x, b in (old_word | pins).items()}
    return DecodedGateBody(tuple(parents), tuple(selectors), tuple(names),
                           ParentStage(ring, reads, len(parents), fixed))
