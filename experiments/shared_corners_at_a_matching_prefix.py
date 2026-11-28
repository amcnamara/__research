"""Order the printed shared-corner packets and find a minimum-loss pinned native extension."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product

from first_parity_at_an_interior_matching_prefix import padded_prefix


def source(demands, preferred=None):
    g = len(demands)
    preferred = (0,)*g if preferred is None else tuple(preferred)
    if (g < 3 or len(preferred) != g or any(x not in (0, 1) for x in preferred)
            or any(pair not in tuple(product(range(2), repeat=2)) for pair in demands)):
        raise ValueError("expected at least three binary demands and one preference per terminal")
    rows = []
    for i, demand in enumerate(demands):
        terminal = (i+1)*(1 if preferred[i] else -1)
        for j in range(3):
            rows.append((-terminal, g+1+(i+j)%g, g+1+(i+j+1)%g))
        for a, b in product(range(2), repeat=2):
            if (a, b) != demand:
                rows.append((terminal, (2*g+1+i)*(1-2*a), (2*g+1+(i+1)%g)*(1-2*b)))
    return tuple(rows)


@dataclass(frozen=True)
class Packet:
    terminal: int
    preferred: int
    left: int
    right: int
    demand: tuple
    corners: tuple
    bridges: tuple


class CornerCycle:
    def __init__(self, rows):
        scopes = defaultdict(list)
        for row in rows:
            if len(row) != 3 or any(type(x) is not int or not x for x in row) or len({abs(x) for x in row}) != 3:
                raise ValueError("expected proper signed triples")
            scopes[tuple(sorted(map(abs, row)))].append(tuple(row))
        edges, terminals, adjacent = {}, {}, defaultdict(set)
        rest = []
        for names, group in scopes.items():
            if len(group) == 1:
                rest.extend(group)
                continue
            common = set.intersection(*(set(r) for r in group))
            if len(group) != 3 or len(common) != 1:
                raise ValueError("expected three distinct corners with one common signed literal")
            lit = common.pop()
            a, b = (n for n in names if n != abs(lit))
            missing = set(product(range(2), repeat=2))-{(int(-a in r), int(-b in r)) for r in group}
            if len(missing) != 1 or abs(lit) in terminals or (a, b) in edges:
                raise ValueError("invalid shared-corner packet")
            terminals[abs(lit)] = lit
            edges[a, b] = lit, missing.pop(), tuple(sorted(group))
            adjacent[a].add(b)
            adjacent[b].add(a)
        if len(edges) < 3 or terminals.keys() & adjacent.keys() or any(len(ns) != 2 for ns in adjacent.values()):
            raise ValueError("the two shared bits of each packet must form a simple cycle")
        bridges, middle = defaultdict(list), {}
        for r in rest:
            pins = [v for v in r if abs(v) in terminals]
            if len(pins) != 1 or pins[0] != -terminals[abs(pins[0])]:
                raise ValueError("every bridge needs the opposite terminal literal")
            bridges[abs(pins[0])].append(r)
            for v in r:
                if v == pins[0]:
                    continue
                if abs(v) in adjacent or middle.setdefault(abs(v), int(v > 0)) != int(v > 0):
                    raise ValueError("bridge variables need one consistent sign")
        self.middle = middle
        self.packets = []
        start = min(adjacent)
        left, right = start, min(adjacent[start])
        while True:
            lit, demand, corners = edges[tuple(sorted((left, right)))]
            body = tuple(sorted(bridges[abs(lit)]))
            if len(body) != 3:
                raise ValueError("each terminal needs three bridge clauses")
            self.packets.append(Packet(abs(lit), int(lit > 0), left, right,
                                       demand if left < right else demand[::-1], corners, body))
            if right == start:
                break
            left, right = right, next(v for v in adjacent[right] if v != left)
        if len(self.packets) != len(edges):
            raise ValueError("the shared auxiliary cycles must be connected")
        self.names = set(terminals) | set(adjacent) | set(middle)

    def ordered(self, grouped):
        corners = tuple(r for p in self.packets for r in p.corners)
        bridges = tuple(p.bridges[j] for j in range(3) for p in self.packets)
        return corners+bridges if grouped else bridges+corners

    def instance(self, grouped):
        g = len(self.packets)
        if g%3:
            raise ValueError("the compared cuts require a multiple of three terminals")
        inst = padded_prefix(self.ordered(grouped))
        return inst, len(inst.old)//32+4*g

    def minimum(self, pins):
        """Two-state min-sum cycle transfer, with traceback to a complete old assignment."""
        if not pins.keys() <= self.names or any(b not in (0, 1) for b in pins.values()):
            raise ValueError("invalid original-variable pins")
        middle = self.middle | {v: b for v, b in pins.items() if v in self.middle}
        choices = []
        for p in self.packets:
            debt = sum(not any(middle[abs(v)] == (v > 0) for v in r if abs(v) != p.terminal)
                       for r in p.bridges)
            terminal = (pins[p.terminal],) if p.terminal in pins else (0, 1)
            local = {}
            for a, b in product(range(2), repeat=2):
                if pins.get(p.left, a) == a and pins.get(p.right, b) == b:
                    local[a, b] = min((debt if t == p.preferred else int((a, b) != p.demand), t)
                                      for t in terminal)
            choices.append(local)
        best = None
        for start in (0, 1):
            costs = {start: 0}
            trace = []
            for local in choices:
                step = {}
                for (a, b), (extra, t) in local.items():
                    if a in costs:
                        candidate = costs[a]+extra, a, t
                        if b not in step or candidate < step[b]:
                            step[b] = candidate
                costs = {b: row[0] for b, row in step.items()}
                trace.append(step)
            if start not in costs or (best is not None and best[0] <= costs[start]):
                continue
            word = dict(middle)
            value = start
            for p, step in zip(reversed(self.packets), reversed(trace)):
                _, previous, terminal = step[value]
                word[p.terminal], word[p.right] = terminal, value
                value = previous
            best = costs[start], word
        if best is None:
            raise ValueError("the supplied boundary has no consistent binary assignment")
        return best

    def extend(self, inst, early, prefix):
        required = {abs(v) for r in inst.clauses[:early] for v in r}
        if prefix.keys() != required or any(b not in (0, 1) for b in prefix.values()):
            raise ValueError("supply all and only the decoded matched prefix coordinates")
        value, native = self.minimum({v: b for v, b in prefix.items() if v in self.names})
        word = {abs(v): 1 for r in inst.old for v in r}
        word.update(native)
        word.update(prefix)
        y = word[inst.switch]
        for j, r in enumerate(inst.old):
            helper = inst.switch+j+1
            if helper not in prefix:
                word[helper] = int(y and word[abs(r[0])] == (r[0] < 0))
        return value, word
