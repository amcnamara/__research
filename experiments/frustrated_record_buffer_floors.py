"""Rational common lower bounds for the cold triangle-record heat bath at separation four."""

from fractions import Fraction as F
from itertools import combinations, product
from math import inf
from random import Random

from counted_boundaries_on_a_private_clause_cycle import IDENTITY, matrix_product
from separated_frustrated_triangle_records import COLD, PATTERNS, TriangleRecordLaw


U = F(7, 40)


def rank_one_minorant(matrix):
    """Return a rank-one lower matrix and its least ratio to a positive entry."""
    a, b, c, d = matrix
    if a*d == b*c:
        return matrix, F(1)
    if min(matrix) <= 0:
        raise ValueError("a non-rank-one buffer must have positive entries")
    cross = F(a*d, b*c)
    scale = min(1, cross)
    lower = tuple(scale*x for x in (a, b, c, F(b*c, a)))
    return lower, min(cross, 1/cross)


class FrustratedBufferFloors:
    """Shared maps for the original and evidenced triangle-record samplers."""

    def _build_maps(self, distances):
        self.distances = distances
        if any(distances[i][j] < 4 for i, j in combinations(self.frustrated, 2)):
            raise ValueError("distinct frustrated triangles must have uncut mark distance at least four")
        self.last_radii = [max(d for d in row if d != inf) for row in distances]
        self.maps = []
        for i, end in enumerate(self.last_radii):
            maps = []
            previous = F(0)
            for r in range(end+1):
                tail = min(F(1), 24*U**r)
                if i not in self.frustrated:
                    tail = min(tail, 3*COLD)
                total = 1-tail if r < end else F(1)
                if total > previous:
                    parents = tuple(j for j, d in enumerate(distances[i]) if 0 < d <= r)
                    maps.append((r, total-previous, parents))
                previous = total
            self.maps.append(tuple(maps))

    def _buffer_starts(self, i, r, known):
        """From each target mark look both ways within its hard-state segment."""
        owners = self.model.owners
        length = len(owners)
        resets = self.private.resets if hasattr(self, "private") else ()
        starts = set()
        for mark in self.positions[i]:
            for step in (-1, 1):
                j = mark
                for distance in range(1, length):
                    boundary = j if step < 0 else (j+1) % length
                    if boundary in resets:
                        break
                    j = (j+step) % length
                    if owners[j] == i:
                        break
                    if owners[j] not in known:
                        if distance <= r:
                            raise ValueError("buffer encountered an unspecified near record")
                        starts.add((mark + (1 if step > 0 else -r)) % length)
                        break
        return starts

    def common_floor(self, i, r, known):
        """Four lower masses shared by every extension of the specified near records."""
        if r == self.last_radii[i]:
            return self.conditional(i, known)
        if r == 0:
            return (F(1)-3*COLD, F(0), F(0), F(0)) if i not in self.frustrated else (F(0),)*4
        starts = self._buffer_starts(i, r, known)
        owners = self.model.owners
        length = len(owners)
        marks = self.positions[i]
        retained = F(1)
        bridges = []
        for first, last in zip(marks, (*marks[1:], marks[0]+length)):
            bridge = IDENTITY
            k = first+1
            while k < last:
                j = k % length
                if j in starts:
                    buffer = IDENTITY
                    for z in range(k, k+r):
                        v = z % length
                        buffer = matrix_product(buffer, self._matrix(v, known[owners[v]]))
                    factor, ratio = rank_one_minorant(buffer)
                    retained *= ratio
                    k += r
                else:
                    factor = self._matrix(j, known.get(owners[j], 0))
                    k += 1
                bridge = matrix_product(bridge, factor)
            bridges.append(bridge)
        masses = []
        for value, core in enumerate(self.core_weights[i]):
            matrix = IDENTITY
            for mark, bridge in zip(marks, bridges):
                matrix = matrix_product(matrix_product(matrix, self._matrix(mark, value)), bridge)
            masses.append(core*(matrix[0]+matrix[3]))
        total = sum(masses)
        return tuple(retained*F(w, total) for w in masses)

    def radius_weights(self, i, values, pins=None):
        allocated = [F(0)]*4
        pins = dict(pins or {})
        for r, mass, parents in self.maps[i]:
            known = {j: values[j] for j in parents if j not in pins} | pins
            floor = list(self.common_floor(i, r, known))
            if i not in self.frustrated:
                floor[0] = max(floor[0], 1-3*COLD)
            left = mass
            increments = []
            for j, limit in enumerate(floor):
                step = min(left, max(0, limit-allocated[j]))
                increments.append(step/mass)
                allocated[j] += step
                left -= step
            if left:
                raise ArithmeticError("buffer floors do not cover the prescribed radius mass")
            yield r, tuple(increments)


class BufferedTriangleRecords(FrustratedBufferFloors, TriangleRecordLaw):
    pass


def load_bounds():
    ordinary_at_strong = 6*(2+24*U**2/(1-U))/512
    strong_at_strong = 6*24*U**3/(1-U)
    all_at_ordinary = 512*6*(16*3*COLD + 24*U**16/(1-U))
    assert ordinary_at_strong + strong_at_strong < F(97, 100)
    assert all_at_ordinary < F(1, 1000)
    return ordinary_at_strong + strong_at_strong, all_at_ordinary


def buffer_checks():
    tested = 0
    for matrix in product(range(1, 5), repeat=4):
        a, b, c, d = matrix
        if not F(1, 2) <= F(a*d, b*c) <= 2:
            continue
        power = IDENTITY
        for r in range(1, 7):
            power = matrix_product(power, matrix)
            lower, ratio = rank_one_minorant(power)
            assert lower[0]*lower[3] == lower[1]*lower[2]
            assert all(ratio*x <= y <= x for x, y in zip(power, lower))
            assert ratio >= ((1-U**r)/(1+U**r))**2
            tested += 1
    for matrix in ((0, 0, 3, 4), (1, 0, 7, 0), (0, 2, 0, 0)):
        assert rank_one_minorant(matrix) == (matrix, 1)
        tested += 1
    return tested


def native_checks():
    from budgeted_cuts_on_euler_clause_orders import order_marks, signed_types, triangle_law
    from check_affine_xor_path_evidence import direct_loss

    # A closed, loopless, six-regular Euler multigraph. Its two frustrated names
    # have minimum transfer distance four, with four ordinary names on the tour.
    visits = (0, 1, 0, 2, 0, 3, 1, 4, 5, 2, 5, 3, 5, 4, 1, 2, 3, 4)
    order = order_marks(visits)
    controls = dict(buffer_floors=0, conditional_atoms=0, radius_mixtures=0, counts=0, draws=0)
    for grouped in (False, True):
        law = triangle_law(order, signed_types(order, grouped), frustrated=(0, 5))
        model = BufferedTriangleRecords(law)
        assert model.distances[0][5] == 4
        for i, maps in enumerate(model.maps):
            cost = lambda j: 512 if j in model.frustrated else 1
            assert sum(m*sum(cost(j) for j in ps) for _, m, ps in maps) < F(97, 100)*cost(i)
        for i in sorted(model.frustrated):
            far = next(j for j in model.frustrated if j != i)
            near = tuple(j for j in range(model.size) if j not in model.frustrated)
            # Enumerate all four alternatives for two near records and the whole far completion.
            for x, y in product(range(4), repeat=2):
                known = dict(zip(near, (x, y, 3, int(grouped))))
                floors = [model.common_floor(i, r, known) for r in (2, 3)]
                for r, floor in zip((2, 3), floors):
                    assert sum(floor) >= 1 - 24*U**r
                    controls["buffer_floors"] += 1
                for z in range(4):
                    full = known | {far: z}
                    exact = model.conditional(i, full)
                    assert all(all(a <= b for a, b in zip(floor, exact)) for floor in floors)
                    controls["conditional_atoms"] += 4*len(floors)
                    # Supply the other ordinary spins as independent pins; the update must
                    # integrate to the same full conditional on this nonempty pinned branch.
                    pins = {near[2]: 3, near[3]: int(grouped)}
                    mixed = [F(0)]*4
                    for (_, p, _), (_, probs) in zip(model.maps[i], model.radius_weights(i, full, pins), strict=True):
                        assert min(probs) >= 0 and sum(probs) == 1
                        for v in range(4):
                            mixed[v] += p*probs[v]
                    assert tuple(mixed) == exact
                    controls["radius_mixtures"] += 1
        z = model.model.full_mass()
        lo, hi = model.partition_interval(F(1, 8))
        assert lo <= z <= hi <= F(9, 8)*lo
        controls["counts"] += 1
        pins = {2: 3, 3: 1, 4: 0}
        sample = model.draw(Random(2059+grouped), pins=pins)
        for j, v in pins.items():
            marks = model.positions[j]
            bits = tuple(sample[f.packet.edge[0]] ^ sample[f.packet.edge[1]]
                         for f in (law.transfers[k] for k in marks))
            assert bits == PATTERNS[v]
        assert direct_loss(law.clauses, sample) >= 2
        controls["draws"] += 1
    single = BufferedTriangleRecords(triangle_law((0, 1, 2), ((0, 1),)*3, frustrated=(0,)))
    assert single.maps == [((0, F(1), ()),)]
    exact = sum(single.record_mass((v,)) for v in range(4))
    assert single.partition_interval(F(1, 1 << 32)) == (exact, exact)
    controls["counts"] += 1
    return controls


def hard_segment_checks():
    from budgeted_cuts_on_euler_clause_orders import order_marks, signed_types, triangle_law
    from evidenced_triangle_records import EvidencedTriangleRecords

    visits = (0, 1, 0, 2, 0, 3, 1, 4, 5, 2, 5, 3, 5, 4, 1, 2, 3, 4)
    order = order_marks(visits)
    law = triangle_law(order, signed_types(order, True), frustrated=(0, 5))
    comparisons = disconnected = 0
    for resets in ((1,), (5, 13), (3, 8, 15), tuple(range(len(order)))):
        state_fields = {law.transfers[k].packet.left: ((0, 1) if k % 2 else (1, 0)) for k in resets}
        model = EvidencedTriangleRecords(law, state_fields=state_fields)
        for i in model.frustrated:
            for r in sorted({min(2, model.last_radii[i]), model.last_radii[i]}):
                known = {j: (i+j) % 4 for j, d in enumerate(model.distances[i]) if 0 < d <= r}
                remaining = sorted(set(range(model.size)) - set(known) - {i})
                # Vary every far label independently across all four alternatives,
                # also testing the extreme completions with all far labels equal.
                cases = {tuple([k]*len(remaining)) for k in range(4)}
                cases.update(tuple(k if j == h else 0 for j in remaining) for h in remaining for k in range(4))
                limits = model.common_floor(i, r, known)
                for x in cases:
                    actual = model.conditional(i, known | dict(zip(remaining, x)))
                    assert all(q <= p for q, p in zip(limits, actual))
                    if r == model.last_radii[i]:
                        assert limits == actual
                    comparisons += 1
                disconnected += sum(model.distances[i][j] == inf for j in remaining)
        if len(resets) == len(order):
            assert all(row == ((0, F(1), ()),) for row in model.maps)
            assert all(d == inf for i, row in enumerate(model.distances) for j, d in enumerate(row) if j != i)
        word = model.draw(Random(731+len(resets)))
        assert all(state_fields[v][word[v]] for v in state_fields)
    assert disconnected > 0
    return dict(conditional_floors=comparisons, disconnected_labels=disconnected, native_draws=4)


if __name__ == "__main__":
    print("Rational rank-one buffer comparisons", buffer_checks())
    print("Distance-four native controls", native_checks())
    print("Hard private-state segments", hard_segment_checks())
    print("Strong and ordinary expected parent weight ratios", [float(q) for q in load_bounds()])
