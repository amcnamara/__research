"""Compute five-occurrence exact covers from their signed clauses at bounded orientable genus."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product

from balanced_incidence_projective_packing import signed_incidence
from planar_faces_of_projective_exact_cover import incidence_word_sum
from projective_edge_bases_for_planar_packets import signed_padded_score
from signed_degree_factor_prediction import UnsupportedPackets


def bit_word(values):
    packed = bytearray((len(values)+7)//8)
    for i, value in enumerate(values):
        packed[i//8] |= value << (i % 8)
    return int.from_bytes(packed, "little")


class QuinticCovers:
    """Recover forced triples from odd co-occurrences and traverse shared variable pairs."""

    def __init__(self, signed, size):
        if size < 3 or not signed or any(len(row) != 3 or len(set(map(abs, row))) != 3
                                         or any(not 1 <= abs(v) <= size for v in row)
                                         for row in signed):
            raise UnsupportedPackets("expected nonempty proper exact-one triples")
        signs = Counter(v for row in signed for v in row)
        if any(sorted((signs[j], signs[-j])) != [0, 5] for j in range(1, size+1)):
            raise UnsupportedPackets("expected five coherently signed uses of every set")
        self.gauge = bit_word([int(bool(signs[-j])) for j in range(1, size+1)])
        self.size = size
        self.rows = [tuple(abs(v)-1 for v in row) for row in signed]
        pairs = [Counter() for _ in range(size)]
        for row in self.rows:
            for v, w in combinations(row, 2):
                pairs[v][w] += 1
                pairs[w][v] += 1
        reached, pending = {0}, [0]
        while pending:
            v = pending.pop()
            for w in pairs[v]:
                if w not in reached:
                    reached.add(w)
                    pending.append(w)
        if len(reached) != size:
            raise UnsupportedPackets("expected a connected quintic incidence")
        self.odd = [(v, *(w for w, multiplicity in neighbors.items() if multiplicity % 2))
                    for v, neighbors in enumerate(pairs)]
        self.derived = set()
        triples = dict.fromkeys(tuple(sorted(r)) for r in self.rows)
        for row in self.odd:
            if len(row) == 3:
                _, w, z = row
                if z in pairs[w]:
                    triple = tuple(sorted(row))
                    self.derived.add(triple)
                    triples[triple] = None
        triples = list(triples)
        shared = defaultdict(list)
        for i, row in enumerate(triples):
            for pair in combinations(row, 2):
                shared[pair].append(i)
        self.walks, seen = [], set()
        for root in range(len(triples)):
            if root in seen:
                continue
            walk, todo = [], deque([root])
            seen.add(root)
            while todo:
                i = todo.popleft()
                walk.append(triples[i])
                for pair in combinations(triples[i], 2):
                    for j in shared.pop(pair, ()):
                        if j not in seen:
                            seen.add(j)
                            todo.append(j)
            self.walks.append(walk)

    def verified(self, word):
        return all(sum(word >> v & 1 for v in row) == 1 for row in self.rows)

    @staticmethod
    def component_words(walk):
        for seed in walk[0]:
            values = {v: int(v == seed) for v in walk[0]}
            for row in walk:
                unknown = [v for v in row if v not in values]
                assert len(unknown) <= 1
                missing = 1-sum(values.get(v, 0) for v in row)
                if not 0 <= missing <= len(unknown):
                    break
                if unknown:
                    values[unknown[0]] = missing
            else:
                yield values

    def words(self, genus_limit=1):
        """A YES of orientable genus g ≥ 1 has at most 1+15(4g−4) public components."""
        if genus_limit < 0:
            raise ValueError("expected a nonnegative orientable genus")
        if genus_limit == 0 or len(self.walks) > 1+15*(4*genus_limit-4):
            return
        options = [list(self.component_words(walk)) for walk in self.walks]
        for choice in product(*options):
            values = [-1]*self.size
            consistent = True
            for local in choice:
                for v, b in local.items():
                    if values[v] >= 0 and values[v] != b:
                        consistent = False
                        break
                    values[v] = b
                if not consistent:
                    break
            if consistent and all(sum(values[v] for v in row) == 1 for row in self.rows):
                yield bit_word(values) ^ self.gauge


def quintic_core_score(rows, names, weights, prime, genus_limit=1):
    instance = signed_incidence(tuple(rows), tuple(names))
    if instance is None:
        return 0
    model = QuinticCovers(instance.rows, instance.size)
    return incidence_word_sum(instance, model.words(genus_limit), weights, prime)


def quintic_padded_score(rows, weights, prime, genus_limit=1):
    def evaluate(core, names, received, field):
        return quintic_core_score(core, names, received, field, genus_limit)

    return signed_padded_score(rows, weights, prime, evaluate)


class QuinticEmbedding:
    """Check an orientable rotation and enumerate the exceptional face choices at fixed genus."""

    def __init__(self, model, rotation):
        self.model = model
        n, m = model.size, len(model.rows)
        neighbors = [set() for _ in range(n+m)]
        for i, row in enumerate(model.rows):
            for v in row:
                neighbors[n+i].add(v)
                neighbors[v].add(n+i)
        if set(rotation) != set(range(n+m)):
            raise ValueError("missing rotation vertices")
        successor = {}
        for v, around in rotation.items():
            if len(around) != len(neighbors[v]) or set(around) != neighbors[v]:
                raise ValueError("rotation does not match the received incidence")
            for i, w in enumerate(around):
                successor[w, v] = (v, around[(i+1) % len(around)])
        self.faces, dual = list(model.rows), [[] for _ in model.rows]
        while successor:
            start = next(iter(successor))
            dart, face = start, []
            while dart in successor:
                face.append(dart[0])
                dart = successor.pop(dart)
            assert dart == start
            variables = tuple(v for v in face if v < n)
            assert len(variables) >= 2
            index = len(self.faces)
            self.faces.append(variables)
            dual.append([])
            for v in face:
                if v >= n:
                    dual[v-n].append(index)
                    dual[index].append(v-n)
        old_faces = len(self.faces)-m
        self.euler = (n+m)-3*m+old_faces
        assert self.euler <= 2 and self.euler % 2 == 0
        self.genus = 1-self.euler//2
        self.order = []
        seen, todo = {0}, deque([0])
        while todo:
            i = todo.popleft()
            self.order.append(i)
            for j in dual[i]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        assert len(seen) == len(self.faces)

    def _extend(self, known, ones, exceptional):
        m = len(self.model.rows)
        for i in self.order:
            face = self.faces[i]
            if i in exceptional or (i >= m and len(face) == 2):
                continue
            if len(face) == 3:
                mask = sum(1 << v for v in face)
                new = mask & ~known
                assert new.bit_count() <= 1
                need = 1-(mask & ones).bit_count()
                if need < 0 or need > new.bit_count():
                    return None
                known |= new
                if need:
                    ones |= new
            else:
                assert len(face) == 4
                start = next(j for j, v in enumerate(face) if known >> v & 1)
                value = (ones >> face[start]) & 1
                for j, v in enumerate(face):
                    target = value ^ ((j-start) % 2)
                    bit = 1 << v
                    if known & bit and int(bool(ones & bit)) != target:
                        return None
                    known |= bit
                    if target:
                        ones |= bit
        assert known.bit_count() == self.model.size
        return ones if self.model.verified(ones) else None

    def words(self, genus_limit):
        if self.genus > genus_limit:
            raise UnsupportedPackets("rotation exceeds the fixed genus budget")
        budget = -2*self.euler
        m = len(self.model.rows)
        long = {i for i in range(m, len(self.faces)) if len(self.faces[i]) >= 5}
        minimum = sum(len(self.faces[i])-2-len(self.faces[i])//2 for i in long)
        if budget < minimum:
            return
        candidates = [i for i in range(m, len(self.faces)) if len(self.faces[i]) in (3, 4)]
        for count in range(min(len(candidates), budget-minimum)+1):
            for extra in combinations(candidates, count):
                exceptional = long.union(extra)
                fields = sorted({v for i in exceptional for v in self.faces[i]})
                boundary = sum(1 << v for v in fields)
                for values in product((0, 1), repeat=len(fields)):
                    ones = sum(value << v for v, value in zip(fields, values))
                    deficits = [len(self.faces[i])-2-sum((ones >> v) & 1 for v in self.faces[i])
                                for i in exceptional]
                    if any(d <= 0 for d in deficits) or sum(deficits) > budget:
                        continue
                    root = sum(1 << v for v in self.model.rows[0])
                    for seed in self.model.rows[0]:
                        first = 1 << seed
                        if (ones ^ first) & root & boundary:
                            continue
                        word = self._extend(boundary | root, ones | first, exceptional)
                        if word is not None:
                            yield word ^ self.model.gauge
