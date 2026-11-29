"""Exact color refinement of literal-pair graphs, using equitable parity-packet counts."""

from collections import Counter
from math import isqrt

from boolean_gates_in_four_lift_matchings import clean_module_groups
from check_sat_loss_at_five_row_junctions import print_native
from ordinary_clause_covers_at_five_row_junctions import ordinary_cover
from robust_matching_repairs_on_four_row_lifts import clause_gate_blocks, colored_links
from sampler_local_views import mgg_edges


def signature(old, counts):
    return old, tuple(sorted(counts.items()))


def reference_batches(order):
    """Base-clause indices in equal reference footprints for the original two-sheet cover."""
    if order < 16 or order & (order-1):
        raise ValueError("the order must be a power of two at least sixteen")
    for j in range(order):
        def row_ids(beta, gamma, delta):
            # Negation pattern (beta, gamma, delta) fixes alpha for each i.
            return [2*((2*i + (delta ^ ((i & j).bit_count() % 2)))*(2*order)
                       + 2*j + beta) + gamma for i in range(order)]

        # Normalized reference costs 5 and 4. Each mixed bin uses 5h/2 + 4h/8.
        for five, four in [((1, 0, 0), (1, 0, 1)),
                           ((0, 1, 0), (0, 1, 1)),
                           ((0, 0, 1), (1, 1, 0))]:
            fives, fours = row_ids(*five), row_ids(*four)
            for i in range(2):
                yield fives[i*order//2:(i+1)*order//2] + fours[i*order//8:(i+1)*order//8]
            yield fours[order//4:]
        six = row_ids(0, 0, 0)
        first, second = six[:order//2], six[order//2:]
        three = row_ids(1, 1, 1)
        if j == 0:
            # The unique NO twist at base row zero is the only C_0 incidence in its bin.
            assert first[0] == 0
            first, three = first[1:] + three[:2], three[2:] + first[:1]
        yield first
        yield second
        yield three


def batched_cover(order, planted):
    original = ordinary_cover(order, 2, planted)
    return [original[2*row + sheet] for batch in reference_batches(order)
            for sheet in range(2) for row in batch]


def reference_translate(vertex, side):
    x, y = divmod(vertex, side)
    return side*x + (y + side//2) % side


def translated_links(side):
    """Proper fifteen-port greedy coloring by half-row translation orbits of reference edges."""
    if side % 2:
        raise ValueError("the reference grid must have even side")
    size = side*side
    translate = [reference_translate(v, side) for v in range(size)]
    edges = {min(a, b)*size + max(a, b) for a, b in mgg_edges(side)}
    used = [0]*size
    for edge in sorted(edges):
        a, b = divmod(edge, size)
        c, d = sorted((translate[a], translate[b]))
        image = c*size + d
        if image < edge:
            continue
        if image not in edges:
            raise ArithmeticError("translation does not preserve the reference graph")
        unavailable = used[a] | used[b]
        assert unavailable == used[c] | used[d]
        bit = (unavailable + 1) & ~unavailable
        color = bit.bit_length()-1
        assert color < 15
        used[a] |= bit
        used[b] |= bit
        yield a, b, color
        if image != edge:
            used[c] |= bit
            used[d] |= bit
            yield c, d, color


class NativePacket:
    def __init__(self, decorated):
        anchor, last, (rows,) = print_native(((1, 2, 3),), decorated)
        self.contacts = [[] for _ in range(5)]
        private = 2*(last-anchor)
        self.initial = (0,)*private+(1,)*len(rows)
        self.neighbors = [[] for _ in self.initial]
        for i in range(private):
            self.neighbors[i].append(i ^ 1)
        for i, row in enumerate(rows, private):
            for v in row:
                name = abs(v)
                if name > anchor:
                    literal = 2*(name-anchor-1)+(v < 0)
                    self.neighbors[literal].append(i)
                    self.neighbors[i].append(literal)
                else:
                    port = name-1+(name == anchor and v < 0)
                    self.contacts[port].append(i)
                    self.neighbors[i].append(-1-port)

    def update(self, old, boundary):
        return tuple(signature(color, Counter(old[i] if i >= 0 else boundary[-1-i] for i in adj))
                     for color, adj in zip(old, self.neighbors))


class ParitySkeleton:
    """Ordered fiber/group partition and its multiplicities, optionally valid to fixed depth."""
    def __init__(self, fibers, groups, populations=None, counts=None, max_rounds=None):
        self.groups = tuple(groups)
        self.populations = tuple(populations) if populations is not None else (1,)*fibers
        self.counts = tuple(counts) if counts is not None else (1,)*len(self.groups)
        self.max_rounds = max_rounds
        if len(self.populations) != fibers or len(self.counts) != len(self.groups):
            raise ValueError("inconsistent multiplicities")
        self.incidence = [[] for _ in self.populations]
        for i, group in enumerate(self.groups):
            for p, v in enumerate(group):
                self.incidence[v].append((p, i))

    @classmethod
    def from_lift(cls, lift):
        return cls(lift.fibers, (g for g, _ in lift.base))


def passive_paths(clauses):
    """Gate count and multiplicities of the exact ordered sequences of passive attachment shores."""
    paths = {}
    gates = 0
    for block in clause_gate_blocks(clauses):
        for x, y, z, _ in block:
            gates += 1
            for m, w in enumerate((0, x, 0, y, z, z)):
                paths.setdefault(w, bytearray()).append((m//2+1) % 3)
    return gates, Counter(bytes(p) for p in paths.values())


def three_round_partition(gates, paths):
    """Literal round-three partition from all actual hub port colors, using the default routing."""
    populations = Counter()
    counts = Counter()

    def insert_module(degrees, weight):
        for s, values in enumerate(degrees):
            for d in values:
                populations[s, d] += weight
        for group, _ in clean_module_groups(degrees):
            counts[group] += weight

    for active in range(3):
        degrees = [[4]*5 for _ in range(3)]
        degrees[active][:2] = [5, 5]
        degrees[(active+1) % 3][4] = 16
        insert_module(degrees, 2*gates)
    counts[5, 5, 5] += 4*gates
    masks = {}
    hub_types = Counter()
    for ports, weight in paths.items():
        side = isqrt(len(ports)-1)+1
        if side not in masks:
            words = [0]*side**2
            for a, b, color in colored_links(side):
                words[a] |= 1 << color
                words[b] |= 1 << color
            masks[side] = words
        for i, mask in enumerate(masks[side]):
            hub_types[mask, ports[i] if i < len(ports) else -1] += weight
    for (mask, passive), weight in hub_types.items():
        degrees = [[12]*13 for _ in range(3)]
        for color in range(15):
            if mask & (1 << color):
                s, i = divmod(color, 6)
                degrees[s][i] = 24
        if passive >= 0:
            degrees[passive][12] = 16
        insert_module(degrees, weight)
    # Each shared fiber was counted once from each of its two modules.
    for key in populations:
        if key[1] in (16, 24):
            assert populations[key] % 2 == 0
            populations[key] //= 2
    ids = {key: j for j, key in enumerate(populations)}
    groups = [tuple(ids[s, d] for s, d in enumerate(g)) for g in counts]
    return ParitySkeleton(len(ids), groups, populations.values(), counts.values(), max_rounds=3)


def native_rounds(skeletons, decorated, limit=None, stop_at_split=False):
    """Return canonical full color histograms for each disjoint component at each round."""
    if any(s.max_rounds is not None and (limit is None or limit > s.max_rounds) for s in skeletons):
        raise ValueError("this fiber partition has a bounded refinement radius")
    tile = NativePacket(decorated)
    colors = [[0]*len(s.populations) for s in skeletons]
    anchors = [(0, 0) for _ in skeletons]
    types = [[0]*len(s.groups) for s in skeletons]
    private = [tile.initial]
    before = 2
    round_id = 0
    histograms = []
    while limit is None or round_id < limit:
        round_id += 1
        inputs = {}
        interiors = []
        all_sigs = set()
        pending_types = []
        raw_keys = []
        anchor_keys = []
        raw_cache = {}
        for sk, raw, anchor, old_types in zip(skeletons, colors, anchors, types):
            new_types = []
            for typ, (a, b, c) in zip(old_types, sk.groups):
                boundary = raw[a], raw[b], raw[c], *anchor
                key = (typ, boundary)
                if key not in inputs:
                    inputs[key] = len(interiors)
                    local = tile.update(private[typ], boundary)
                    interiors.append(local)
                    all_sigs.update(local)
                new_types.append(inputs[key])
            pending_types.append(new_types)
            new_raw = []
            for v, inc in enumerate(sk.incidence):
                seen = Counter()
                for port, group in inc:
                    seen[port, old_types[group]] += sk.counts[group]
                pop = sk.populations[v]
                profile = tuple(sorted((p, t, total) for (p, t), total in seen.items()))
                key = raw[v], pop, profile
                if key not in raw_cache:
                    neighbors = Counter({raw[v]: pop})
                    for p, t, total in profile:
                        for j in tile.contacts[p]:
                            neighbors[private[t][j]] += 4*total
                    if any(total % pop for total in neighbors.values()):
                        raise ValueError("raw partition has unequal neighbor counts")
                    raw_cache[key] = signature(raw[v], {j: n//pop for j,n in neighbors.items()})
                new_raw.append(raw_cache[key])
            raw_keys.append(new_raw)
            all_sigs.update(new_raw)
            totals = Counter()
            for typ, weight in zip(old_types, sk.counts):
                totals[typ] += weight
            keys = []
            for k in (0, 1):
                neighbors = Counter({anchor[1-k]: 1})
                for typ, total in totals.items():
                    for j in tile.contacts[3+k]:
                        neighbors[private[typ][j]] += 16*total
                keys.append(signature(anchor[k], neighbors))
            anchor_keys.append(keys)
            all_sigs.update(keys)
        labels = {k: i for i, k in enumerate(sorted(all_sigs))}
        colors = [[labels[k] for k in keys] for keys in raw_keys]
        anchors = [tuple(labels[k] for k in keys) for keys in anchor_keys]
        intern = {}
        lookup = []
        for local in interiors:
            values = tuple(labels[k] for k in local)
            lookup.append(intern.setdefault(values, len(intern)))
        private = list(intern)
        types = [[lookup[t] for t in part] for part in pending_types]
        hist = []
        for sk, raw, anchor, part in zip(skeletons, colors, anchors, types):
            counts = Counter(anchor)
            for v, pop in zip(raw, sk.populations):
                counts[v] += 4*pop
            totals = Counter()
            for t, w in zip(part, sk.counts):
                totals[t] += 16*w
            for t, mult in totals.items():
                for v, cnt in Counter(private[t]).items():
                    counts[v] += mult*cnt
            hist.append(counts)
        histograms.append(hist)
        if len(labels) == before or (stop_at_split and hist[0] != hist[1]):
            break
        before = len(labels)
    return histograms
