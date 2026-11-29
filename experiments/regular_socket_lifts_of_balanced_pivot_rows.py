"""Randomly regularize the exterior variables while preserving each balanced pivot."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from random import SystemRandom

from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, round_product


def ball(graph, starts, radius, omitted=None):
    distances = dict.fromkeys(starts, 0)
    queue = deque(distances)
    while queue:
        vertex = queue.popleft()
        distance = distances[vertex]
        if distance == radius:
            continue
        for neighbor in graph[vertex]:
            if neighbor in distances or (omitted and {vertex, neighbor} == omitted):
                continue
            distances[neighbor] = distance + 1
            queue.append(neighbor)
    return distances


def bounded_shuffle(labels, rng, attempts):
    """A failed fair-bit rejection cap triggers the fixed YES output."""
    for j in range(len(labels) - 1, 0, -1):
        for _ in range(attempts):
            choice = rng.getrandbits(j.bit_length())
            if choice <= j:
                labels[j], labels[choice] = labels[choice], labels[j]
                break
        else:
            return False
    return True


class SocketLift:
    def __init__(self, base, copies, degree, rng=None, placements=None, by_sign=False):
        self.base = tuple(tuple(star) for star in base)
        if not self.base or not self.base[0] or len(self.base[0]) % 4:
            raise ValueError("a nonempty balanced source is required")
        width = len(self.base[0])
        if copies < 1 or degree < 2 or degree % 2:
            raise ValueError("need positive multiplicity and positive even exterior degree")
        if any(len(star) != width or 0 in star or len(set(map(abs, star))) != width
               for star in self.base):
            raise ValueError("all stars must have the same width and distinct nonzero types")
        self.copies = copies
        self.degree = degree
        self.by_sign = by_sign
        self.labels = []
        self.positions = defaultdict(list)
        self.groups = defaultdict(list)
        self.clouds = {}
        self.graph = defaultdict(set)
        for star in self.base:
            for _ in range(copies):
                index = len(self.labels)
                self.labels.append([0] * width)
                for port, literal in enumerate(star):
                    self.positions[abs(literal)].append((index, port))
                    self.groups[literal if by_sign else abs(literal)].append((index, port))
        if placements is not None and set(placements) != set(self.groups):
            raise ValueError("a placement is required for each occurrence group")
        if rng is None:
            rng = SystemRandom()
        attempts = (16 * width * len(self.labels)).bit_length()
        first = 1
        for site, ports in sorted(self.positions.items()):
            count, remainder = divmod(len(ports), degree)
            if remainder:
                raise ValueError("type occurrence count must be divisible by the degree")
            self.clouds[site] = range(first, first + count)
            first += count
        for group, ports in sorted(self.groups.items()):
            cloud = self.clouds[abs(group)]
            quotas = [degree] * len(cloud)
            if by_sign:
                positive = len(self.groups.get(abs(group), ()))
                whole, extra = divmod(positive, len(cloud))
                quotas = [whole + (i < extra) for i in range(len(cloud))]
                if group < 0:
                    quotas = [degree - quota for quota in quotas]
            if placements is None:
                indices = [i for i, quota in enumerate(quotas) for _ in range(quota)]
                if not bounded_shuffle(indices, rng, attempts):
                    raise TimeoutError("fair-bit shuffle exhausted its cap")
            else:
                indices = placements[group]
                if Counter(indices) != {i: quota for i, quota in enumerate(quotas) if quota}:
                    raise ValueError("each clone must use its exact socket quota")
            for (index, port), offset in zip(ports, indices, strict=True):
                clone = cloud[offset]
                self.labels[index][port] = clone
                self.graph[~index].add(clone)
                self.graph[clone].add(~index)

    def materialize(self):
        for index, labels in enumerate(self.labels):
            parent = index // self.copies
            signed = tuple(clone if name > 0 else -clone
                           for name, clone in zip(self.base[parent], labels, strict=True))
            yield parent, signed

    def decode_exterior(self, word):
        probabilities = {v: Fraction(sum(word[i] for i in cloud), len(cloud))
                         for v, cloud in self.clouds.items()}
        return round_product(self.base, probabilities)

    def edge(self, port):
        index, slot = port
        return ~index, self.labels[index][slot]

    def swap(self, first, second):
        i, u = first
        j, v = second
        a, x = self.edge(first)
        b, y = self.edge(second)
        source = self.base[i // self.copies][u]
        target = self.base[j // self.copies][v]
        if a == b or x == y or abs(source) != abs(target) or (self.by_sign and source != target):
            raise ValueError("need distinct stars and clones from the same occurrence group")
        for left, right in ((a, x), (b, y)):
            self.graph[left].remove(right)
            self.graph[right].remove(left)
        for left, right in ((a, y), (b, x)):
            self.graph[left].add(right)
            self.graph[right].add(left)
        self.labels[i][u], self.labels[j][v] = y, x

    def on_short_cycle(self, port, length):
        a, x = self.edge(port)
        return x in ball(self.graph, [a], length - 1, {a, x})

    def remove_short_cycles(self, length, budget):
        """Return the actual switches, or None if the repair cannot meet its budget."""
        if length < 2 or budget < 0:
            raise ValueError("invalid cycle cutoff or repair budget")
        switches = []
        for ports in self.groups.values():
            for port in ports:
                while self.on_short_cycle(port, length):
                    if len(switches) >= budget:
                        return None
                    excluded = ball(self.graph, self.edge(port), length)
                    partner = next((other for other in ports
                                    if all(e not in excluded for e in self.edge(other))
                                    and not self.on_short_cycle(other, length)), None)
                    if partner is None:
                        return None
                    self.swap(port, partner)
                    switches.append((port, partner))
        return switches

    def join_components(self):
        """A same-type switch joins two even-degree components at each step."""
        component = {}
        for root in self.graph:
            if root not in component:
                component.update(dict.fromkeys(ball(self.graph, [root], len(self.graph)), root))
        parent = {v: v for v in component.values()}

        def find(v):
            while v != parent[v]:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        switches = []
        for ports in self.groups.values():
            anchor = ports[0]
            for other in ports[1:]:
                a = find(component[~anchor[0]])
                b = find(component[~other[0]])
                if a != b:
                    self.swap(anchor, other)
                    parent[b] = a
                    switches.append((anchor, other))
        if len(switches) != len(parent) - 1:
            raise ValueError("the original type incidence graph must be connected")
        return switches


def parameters(stars, degree=2**27, deviation=Fraction(147, 10**6),
               repair_fraction=Fraction(1, 2**25), log_two_upper=Fraction(694, 1000),
               by_sign=False):
    """Compute a polynomial lift size using rational tests for the two bad events."""
    if stars < 1 or degree < 2 or degree % 2 or deviation <= 0 or repair_fraction <= 0:
        raise ValueError("invalid lift parameters")
    # log(2) = 2 sum (1/3)^(2j+1)/(2j+1). Certify a requested rational upper bound.
    power = Fraction(1, 3)
    partial = Fraction(0)
    for j in range(log_two_upper.denominator.bit_length() * 2 + 12):
        partial += 2 * power / (2*j + 1)
        power /= 9
        if partial >= log_two_upper:
            raise ValueError("logarithm bound must be strictly above log(2)")
        if partial + Fraction(9, 4) * power / (2*j + 3) <= log_two_upper:
            break
    else:
        raise ValueError("logarithm upper bound was too close to certify")
    rate = (60 if by_sign else 15) * deviation**2 - 60 * log_two_upper / degree
    return parameters_at_rate(stars,degree,repair_fraction,rate,by_sign)


def parameters_at_rate(stars,degree,repair_fraction,rate,by_sign,condition_groups=0):
    """Select replication and cycle budgets at a proved per-star exponential rate."""
    if stars<1 or degree<2 or degree%2 or repair_fraction<=0 or condition_groups<0:
        raise ValueError("invalid lift parameters")
    if rate <= 0:
        raise ValueError("degree does not pay for the uniform word bound")
    delta = max(60, degree)
    minimum_length = 4
    if by_sign:
        # A radius-2j tree around one star has at least (59 * (D-1))^j stars.
        growth = 59 * (degree - 1)
        level = growth
        while level * repair_fraction < 1:
            minimum_length += 4
            level *= growth
    copies = degree * (((stars + 1)**4 + degree - 1) // degree)
    while True:
        total = stars * copies
        length = minimum_length
        while delta**(8 * (length + 1)) <= copies:
            length += 1
        budget = min(int(repair_fraction * total), copies // (4 * length))
        conditioning = condition_groups * (60*total+1).bit_length()
        if (copies >= 2 * length and rate * total >= 4+conditioning
                and 16 * delta**(length + 3) < copies
                and 64 * delta**(length + 1) * stars <= budget):
            return copies, length, budget
        copies *= 2


def fixed_yes(degree, rows_per_pivot=30):
    """A finite labeled circulant with exactly balanced pivots and an all-odd zero word."""
    if degree < 2 or degree % 2 or rows_per_pivot < 2 or rows_per_pivot % 2:
        raise ValueError("both degrees must be positive and even")
    side = rows_per_pivot * ((degree + rows_per_pivot - 1) // rows_per_pivot)
    for shift in range(degree):
        for start in range(0, side, rows_per_pivot):
            pivot = 2*side + 1 + (shift*side + start) // rows_per_pivot
            for j in range(rows_per_pivot):
                positive = 2*j < rows_per_pivot
                a = start + j + 1
                b = side + 1 + (start + j + shift) % side
                yield pivot if positive else -pivot, a, -b if positive else b


def randomized_rows(base, rng=None, degree=2**27, deviation=Fraction(147, 10**6),
                    repair_fraction=Fraction(1, 2**25), log_two_upper=Fraction(694, 1000),
                    by_sign=False):
    """One-sided randomized reduction from connected, pure 15+15 stars to signed triples."""
    base = tuple(tuple(star) for star in base)
    if not base or any(len(star) != 60 for star in base):
        raise ValueError("the source must contain pure 30-row pivots")
    copies, length, budget = parameters(len(base), degree, deviation, repair_fraction,
                                        log_two_upper, by_sign)
    try:
        lift = SocketLift(base, copies, degree, rng=rng, by_sign=by_sign)
    except TimeoutError:
        return fixed_yes(degree)
    if lift.remove_short_cycles(length, budget) is None:
        return fixed_yes(degree)
    lift.join_components()
    return iter(ordinary_rows(tuple(lift.materialize())))


def sign_stratified_rows(base, rng=None):
    """Small fixed degree obtained by rounding the positive occurrence quota of each clone."""
    return randomized_rows(base, rng=rng, degree=29_236_594,
                           deviation=Fraction(153974692877, 10**15),
                           repair_fraction=Fraction(1, 2**50),
                           log_two_upper=Fraction(69314718056, 10**11), by_sign=True)
