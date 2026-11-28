"""Recombine contiguous terminal and bridge values from decoded shared-corner prefix samples."""

from dataclasses import dataclass
from itertools import product


@dataclass
class Mosaic:
    loss: int
    donors: tuple
    word: dict

    @property
    def intervals(self):
        return max(1, sum(x != y for x, y in zip(self.donors, self.donors[1:]+self.donors[:1])))

    def guarded_word(self, instance):
        """Complete the fresh positive padding and all old-clause helpers at switch one."""
        values = {abs(v): 1 for row in instance.old for v in row}
        values.update(self.word)
        values[instance.switch] = 1
        for h, row in enumerate(instance.old):
            values[instance.switch+1+h] = int(values[abs(row[0])] == (row[0] < 0))
        return values


class CornerParticles:
    """The supplied bridge order gives v_i in the traversal of the printed corner cycle."""

    def __init__(self, cycle, bridges, ancestors):
        self.cycle = cycle
        self.bridges = tuple(bridges)
        self.size = g = len(cycle.packets)
        if len(bridges) != g or set(bridges) != set(cycle.middle) or not ancestors:
            raise ValueError("one bridge per terminal and a nonempty population are required")
        for i, p in enumerate(cycle.packets):
            wanted = {frozenset((bridges[(i+j) % g], bridges[(i+j+1) % g])) for j in range(3)}
            actual = {frozenset(abs(lit) for lit in row if abs(lit) != p.terminal) for row in p.bridges}
            if wanted != actual:
                raise ValueError("the bridge order must follow the three printed clause pairs")
        self.ancestors = ancestors
        names = set(bridges) | {p.terminal for p in cycle.packets}
        for a in ancestors:
            if not names <= a.keys() or any(a[v] not in (0, 1) for v in names):
                raise ValueError("each ancestor must supply all early terminal and bridge bits")
        self.sites = [[(int(a[p.terminal] == p.preferred), int(a[v] == cycle.middle[v])) for a in ancestors]
                      for p, v in zip(cycle.packets, bridges)]

    def complete(self, donors):
        if len(donors) != self.size or any(j not in range(len(self.ancestors)) for j in donors):
            raise ValueError("supply a valid donor at each cycle position")
        pins = {}
        for p, v, j in zip(self.cycle.packets, self.bridges, donors):
            pins[p.terminal] = self.ancestors[j][p.terminal]
            pins[v] = self.ancestors[j][v]
        loss, word = self.cycle.minimum(pins)
        return Mosaic(loss, tuple(donors), word)

    def fixed_blocks(self, length):
        """Find a passing cover using fixed intervals, or return None if a block lacks a donor."""
        if type(length) is not int or length < 8 or length % 8 or self.size % 8:
            raise ValueError("the length and cycle size must be positive multiples of eight")
        demands = {p.demand for p in self.cycle.packets}
        if demands not in ({(0, 1)}, {(1, 0)}):
            raise ValueError("the fixed-block guarantee uses the conflicting demand cycle")
        donors = []
        for start in range(0, self.size, length):
            stop = min(start+length, self.size)
            needed = (stop-start)//8+1
            for j in range(len(self.ancestors)):
                if (all(self.sites[i][j][1] for i in range(start, stop)) and
                        sum(self.sites[i][j][0] for i in range(start, stop, 2)) >= needed):
                    donors.extend([j]*(stop-start))
                    break
            else:
                return None
        return self.complete(donors)

    def singleton_choices(self):
        """Prefer a true bridge at every site and a preferred terminal on the even sublattice."""
        donors = []
        for i, pairs in enumerate(self.sites):
            donors.append(max(range(len(pairs)), key=lambda j: (pairs[j][1], (1-i % 2)*pairs[j][0])))
        return self.complete(donors)

    def optimum(self, limit):
        """Return a minimum literal loss using at most limit cyclic donor intervals."""
        g = self.size
        if type(limit) is not int or not 1 <= limit <= g:
            raise ValueError("the interval limit must lie between one and the cycle length")
        before = [{t for t, _ in self.sites[i]} for i in (g-3, g-2)]
        best = None
        for j, (last_t, last_v) in enumerate(self.sites[-1]):
            for a, b, z in product(*before, (0, 1)):
                start = j, a, b, last_t, last_v, z
                found = self._from_start(start, limit)
                if found is not None and (best is None or found[:2] < best[:2]):
                    best = found
        result = self.complete(best[2])
        assert result.loss == best[0] and result.intervals <= limit
        return result

    def _from_start(self, start, limit):
        current = {(start, 0): 0}
        trace = []
        for i, pairs in enumerate(self.sites):
            wanted = self.cycle.packets[i-1].demand
            next_cost, previous = {}, {}
            for key, loss in current.items():
                (old, a, b, c, v, z), cuts = key
                for j, (t, bridge) in enumerate(pairs):
                    new_cuts = cuts+int(j != old)
                    if new_cuts > limit:
                        continue
                    bridge_cost = (1-v)*(1-bridge)*(a+b+c)
                    for shared in (0, 1):
                        k = (j, b, c, t, bridge, shared), new_cuts
                        value = loss+bridge_cost+(1-c)*int((z, shared) != wanted)
                        if k not in next_cost or value < next_cost[k]:
                            next_cost[k], previous[k] = value, key
            current = next_cost
            trace.append(previous)
        endings = [(v, cuts) for (state, cuts), v in current.items() if state == start]
        if not endings:
            return None
        cost, cuts = min(endings)
        key = start, cuts
        donors = []
        for previous in reversed(trace):
            donors.append(key[0][0])
            key = previous[key]
        return cost, max(1, cuts), tuple(reversed(donors))
