"""Turn an old graph cover into two actual full words under shared wiring.

Use the recovered physical sets, the received checks, and the scaled old
reading. Never request a hidden sign, lift multiplier, or pre-shuffle word.
"""
from dataclasses import dataclass
from itertools import product

from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import dot
from restoring_graph_blocks_from_numbered_pad_measurements import recover


@dataclass(frozen=True)
class Lift:
    word: tuple
    initial: tuple
    graph_values: tuple
    trials: int


class Section:
    def __init__(self, q, H, project, blocks, graph_size, zero_pads):
        self.q, self.H, self.project = q, tuple(map(tuple, H)), project
        self.blocks = tuple(map(tuple, blocks))
        self.g = graph_size
        n = sum(map(len, self.blocks))
        if sorted(i for row in self.blocks for i in row) != list(range(n)):
            raise ValueError("invalid physical partition")
        self.free = {i for i in range(n) if all(h[i] == 0 for h in self.H)}
        pads = set(zero_pads)
        self.scalar = next(i for i in range(graph_size, len(self.blocks)) if i not in pads)
        self.keys = tuple(range(graph_size))+(self.scalar,)
        forced = {i for j in pads for i in self.blocks[j]}
        live = tuple(i for i in range(n) if i not in forced)
        self.rows = []
        self.values = []
        for w in basis(q, (tuple(h[i] for i in live) for h in self.H), len(live)):
            v = [0]*n
            for i, x in zip(live, w):
                v[i] = x
            self.rows.append(tuple(v))
            reading = project(v)
            self.values.append(tuple(reading[i] for i in self.keys))
        self.private = tuple(basis(q, (tuple(h[i] for i in group) for h in self.H),
                                   len(group)) for group in self.blocks)

    def extend(self, supplied):
        q = self.q
        old = self.project(supplied)
        target = tuple(old[i] for i in self.keys)
        if not target[-1]:
            target = target[:-1]+(1,)
        equations = [tuple(col)+(-x,) for col, x in zip(zip(*self.values), target)]
        coeffs = next(r for r in basis(q, equations, len(self.rows)+1) if r[-1])
        inv = pow(coeffs[-1], -1, q)
        initial = tuple(dot(coeffs[:-1], col)*inv % q for col in zip(*self.rows))
        wanted = self.project(initial)
        if tuple(wanted[i] for i in self.keys) != target:
            raise ValueError("wrong section")
        answer = list(initial)
        trials = 0
        for i, ids in enumerate(self.blocks):
            if not wanted[i]:
                continue
            # A local unit can have been assigned to a different block.
            # It is filled globally below, whatever this local solve uses.
            local = self.private[i]
            columns = tuple(zip(*local)) if local else ((),)*len(ids)
            for coeff in product(range(q), repeat=len(local)):
                trials += 1
                row = [(initial[j]+dot(coeff, c)) % q for j, c in zip(ids, columns)]
                if all(x or j in self.free for j, x in zip(ids, row)):
                    for j, x in zip(ids, row):
                        answer[j] = x
                    break
            else:
                raise ValueError("no full-support representative")
        for j in self.free:
            answer[j] = 1
        if self.project(answer) != wanted or any(dot(h, answer) % q for h in self.H):
            raise ValueError("changed old symbol or violated a received check")
        return Lift(tuple(answer), initial, target[:-1], trials)


def from_scattered(q, checks, d, m, ell, s1, k, named_pads, graph_size, zero_pads):
    obj = recover(q, checks, d, m, ell, s1, k, named_pads)
    return Section(q, obj.H, obj.project, obj.named, graph_size, zero_pads)


def extend_pair(three, five, x, y):
    """Return both full physical words, or None outside the graph-cover promise."""
    a, b = three.project(x), five.project(y)
    if three.g != five.g or any(not a[i] and not b[i] for i in range(three.g)):
        return None
    u, v = three.extend(x).word, five.extend(y).word
    if not all(i or j for i, j in zip(u, v, strict=True)):
        raise ValueError("shared physical alignment failed")
    return u, v
