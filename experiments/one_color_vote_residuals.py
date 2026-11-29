"""Pinned-color binary clauses, exact implication witnesses and uniform failed-row walks."""

from collections import defaultdict, deque

from sampling_a_random_clause_forest import implication_components


def color_classes(model):
    groups = defaultdict(list)
    for i in range(len(model.names)):
        key = tuple((g >> i) & 1 for g in model.shifts[1:3])
        groups[key].append(i)
    shores = sorted(groups.values(), key=lambda shore: shore[0])
    if len(shores) != 3 or (0,0) in groups:
        raise ValueError("expected three colors distinguished by the homogeneous parity kernel")
    return tuple(tuple(shore) for shore in shores)


def choose_set_bit(bits, count, rng):
    """Select a uniformly random set position with one uniform integer and logarithmic depth."""
    rank = rng.randrange(count)
    offset = 0
    while bits & (bits-1):
        half = bits.bit_length() // 2
        lower = bits & ((1 << half)-1)
        weight = lower.bit_count()
        if rank < weight:
            bits = lower
        else:
            bits >>= half
            offset += half
            rank -= weight
    return offset + bits.bit_length()-1


class VoteResidual:
    def __init__(self, model, colors, fixed, pin_word):
        if not 0 <= fixed < 3:
            raise ValueError("select one of the three colors")
        size = len(model.names)
        self.pin_mask = sum(1 << i for i in colors[fixed])
        self.pin_word = pin_word & self.pin_mask
        self.free_colors = tuple(shore for j,shore in enumerate(colors) if j != fixed)
        self.side = [-1] * size
        for side, shore in enumerate(self.free_colors):
            for i in shore:
                self.side[i] = side
        self.rows = []
        self.incidence = [0] * size
        self.false_zero = [0,0]
        for row in model.rows:
            lits = sorted(row, key=lambda v:self.side[abs(v)-1])
            if tuple(self.side[abs(v)-1] for v in lits) != (-1,0,1):
                raise ValueError("each row must meet every supplied color once")
            pin = lits[0]
            if (self.pin_word >> (abs(pin)-1) & 1) == (pin > 0):
                continue
            mark = 1 << len(self.rows)
            self.rows.append(tuple(lits[1:]))
            for side, lit in enumerate(lits[1:]):
                self.incidence[abs(lit)-1] |= mark
                if lit > 0:
                    self.false_zero[side] |= mark

    def lift(self, free_word):
        return (free_word & ~self.pin_mask) | self.pin_word

    def exact_solution(self):
        size = len(self.side)
        labels = implication_components(size, self.rows)
        if any(labels[i] == labels[-i] for i in range(1,size+1)):
            return None
        return self.lift(sum(1 << (i-1) for i in range(1,size+1) if labels[i] > labels[-i]))

    def false_sides(self, word):
        sides = self.false_zero.copy()
        for i,side in enumerate(self.side):
            if side >= 0 and word >> i & 1:
                sides[side] ^= self.incidence[i]
        return sides

    def visits(self, moves, rng, start=None):
        """Include the fair initial report and each true, uniformly repaired binary clause."""
        if type(moves) is not int or moves < 0:
            raise ValueError("use a nonnegative integral move limit")
        word = self.lift(rng.getrandbits(len(self.side)) if start is None else start)
        sides = self.false_sides(word)
        failed = sides[0] & sides[1]
        for step in range(moves+1):
            count = failed.bit_count()
            yield word,count
            if not count or step == moves:
                return
            index = choose_set_bit(failed,count,rng)
            side = rng.randrange(2)
            site = abs(self.rows[index][side])-1
            word ^= 1 << site
            sides[side] ^= self.incidence[site]
            failed = sides[0] & sides[1]

    def disjoint_contradictions(self, word, rng):
        """Certify a lower bound by clause-disjoint contradictions, one per selected failed row."""
        sides = self.false_sides(word)
        failed = sides[0] & sides[1]
        available = [not (failed >> j & 1) for j in range(len(self.rows))]
        graph = defaultdict(list)
        for j,(a,b) in enumerate(self.rows):
            if available[j]:
                graph[-a].append((b,j))
                graph[-b].append((a,j))
        for neighbors in graph.values():
            rng.shuffle(neighbors)

        def implication_path(start):
            parents = {start:None}
            queue = deque([start])
            while queue:
                here = queue.popleft()
                for there,j in graph[here]:
                    if not available[j] or there in parents:
                        continue
                    parents[there] = here,j
                    if there == -start:
                        path = []
                        while there != start:
                            there,index = parents[there]
                            path.append(index)
                        return tuple(reversed(path))
                    queue.append(there)
            return None

        missing = [j for j in range(len(self.rows)) if failed >> j & 1]
        rng.shuffle(missing)
        certificates = []
        for j in missing:
            a,b = self.rows[j]
            left = implication_path(a)
            if left is None:
                continue
            right = implication_path(b)
            if right is None:
                continue
            for index in (*left,*right):
                available[index] = False
            certificates.append((j,left,right))
        return certificates

    def paired_contradictions(self, word, rng):
        """Pair clauses false at opposite free words, using mixed-clause directed paths."""
        initial, opposite, graph = [], [], defaultdict(list)
        for j,pair in enumerate(self.rows):
            truth = [((word >> (abs(lit)-1)) & 1) == (lit > 0) for lit in pair]
            if truth[0] != truth[1]:
                i = truth.index(True)
                graph[-pair[i]].append((pair[1-i],j))
            elif truth[0]:
                opposite.append(j)
            else:
                initial.append(j)
        rng.shuffle(initial)
        rng.shuffle(opposite)
        for neighbors in graph.values():
            rng.shuffle(neighbors)
        available = [True] * len(self.rows)

        def paths(start, targets):
            parents = {start:None}
            queue = deque([start])
            while queue and any(end not in parents for end in targets):
                here = queue.popleft()
                for there,j in graph[here]:
                    if available[j] and there not in parents:
                        parents[there] = here,j
                        queue.append(there)
            if any(end not in parents for end in targets):
                return None
            routes = []
            for end in targets:
                route = []
                while end != start:
                    end,index = parents[end]
                    route.append(index)
                routes.append(list(reversed(route)))
            return routes

        certificates = []
        for j in initial:
            for pos,k in enumerate(opposite):
                targets = tuple(-lit for lit in self.rows[k])
                walks = []
                for lit in self.rows[j]:
                    found = paths(lit,targets)
                    if found is None:
                        break
                    first, second = found
                    walks.append(tuple(first+[k]+list(reversed(second))))
                if len(walks) != 2:
                    continue
                certificates.append((j,*walks))
                for walk in walks:
                    for index in walk:
                        available[index] = False
                opposite.pop(pos)
                break
        return certificates


def check_contradictions(rows, certificates):
    used = set()
    for j, left, right in certificates:
        found = {j}
        for start, path in zip(rows[j], (left,right)):
            here = start
            for index in path:
                a,b = rows[index]
                if a == -here:
                    here = b
                elif b == -here:
                    here = a
                else:
                    raise ValueError("a path step is absent from the implication graph")
                found.add(index)
            if here != -start:
                raise ValueError("a witness path did not force its starting literal false")
        if used.intersection(found):
            raise ValueError("the unsatisfiable subformulas share a clause")
        used.update(found)
    return len(certificates)
