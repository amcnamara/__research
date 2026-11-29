"""Read shared Fourier tables and round repeated clause-label answers to original SAT bits."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import round_product, star_loss


def undo_native_copies(printed, word, ordinary_rows, inherited_stars, replicas, layers):
    """Use signed compiler embeddings, then condition successively on preceding exterior bits.

    Each replica maps the pre-join exterior names to signed received physical names.
    Each layer is (preceding retained stars, {old site: signed copies in the next layer}).
    Stars list the positive bank pairs before the negative bank pairs, counting tokens.
    """
    if ordinary_rows <= 0 or len(printed) not in (19*ordinary_rows, 25*ordinary_rows):
        raise ValueError("invalid attached ordinary row count for this native printer")
    if any(word.get(abs(lit)) not in (0, 1) for row in printed for lit in row):
        raise ValueError("supply a complete Boolean word on received names")
    actual = loss(printed, word)
    if 32*actual >= 3*ordinary_rows:
        raise ValueError("the supplied word does not pass the strict native verifier")
    best, source = None, None
    for names in replicas:
        restricted = {v: word[abs(w)] ^ (w < 0) for v, w in names.items()}
        score = sum(star_loss(star, restricted) for star in inherited_stars)
        if best is None or score < best:
            best, source = score, restricted
    if source is None:
        raise ValueError("at least one inherited replica is required")
    reports = []
    for stars, clouds in layers:
        # A clone removed by public pruning has no received bit. Fill its
        # original name by zero, using the compiler's switch afterwards.
        means = {site: F(sum(source.get(abs(w), 0) ^ (w < 0) for w in copies), len(copies))
                 for site, copies in clouds.items()}
        source, spent, independent = round_product(stars, means)
        reports.append((independent, spent))
    return source, actual, best, reports


def squared_spectrum(table):
    """Exact Walsh weights of a folded sign oracle in binary mask order."""
    n = len(table)
    if not n or n & (n-1) or any(s not in (-1, 1) for s in table):
        raise ValueError("expected a power-of-two table of signs")
    if any(table[i] != -table[n-1-i] for i in range(n)):
        raise ValueError("the right function must reverse under simultaneous complement")
    coeff = list(table)
    stride = 1
    while stride < n:
        for start in range(0, n, 2*stride):
            for i in range(start, start+stride):
                a, b = coeff[i], coeff[i+stride]
                coeff[i], coeff[i+stride] = a+b, a-b
        stride *= 2
    return {mask: F(a*a, n*n) for mask, a in enumerate(coeff) if a}


def right_member(weights, points):
    """Output the exact law of one uniformly sampled element of the Fourier set."""
    result = Counter()
    for mask, mass in weights.items():
        size = mask.bit_count()
        if size % 2 != 1 or mask >= 1 << len(points) or mass < 0:
            raise ValueError("expected an odd Fourier set on the satisfying points")
        for i, y in enumerate(points):
            if mask >> i & 1:
                result[y] += F(mass)/size
    if sum(result.values()) != 1:
        raise ValueError("Fourier weights must sum to one")
    return result


def read_named_table(right, scope, points):
    """Read one conjunction using shared canonical (scope, mask) addresses.

    The point IDs are full within-scope truth assignments. The default at an
    unprinted canonical address is the same for every conjunction that uses it.
    """
    if len(set(points)) != len(points) or not points or min(points) < 0:
        raise ValueError("expected distinct satisfying truth assignments")
    masks = [0]
    for y in points:
        masks += [s | (1 << y) for s in masks]
    domain = masks[-1]
    signs = []
    for mask in masks:
        complement = domain ^ mask
        bit = right.get((scope, min(mask, complement)), 0)
        if bit not in (0, 1):
            raise ValueError("canonical right answers must be Boolean")
        signs.append(1-2*(bit ^ (mask > complement)))
    weights = squared_spectrum(signs)
    return weights, right_member(weights, points)


def thinned_projections(weights, projection, noise):
    """Law of the parity projection after independent deletion of right labels."""
    result = Counter()
    for mask, mass in weights.items():
        cells = {0: mass}
        for i, z in enumerate(projection):
            if not mask >> i & 1:
                continue
            new = Counter()
            for parity, p in cells.items():
                new[parity] += noise*p
                new[parity ^ (1 << z)] += (1-noise)*p
            cells = new
        result.update(cells)
    return result


def odd_collision_floor(copies, eta=F(1, 2**25)):
    if copies < 60:
        raise ValueError("the balanced printer uses sixty distinct indices")
    fair = F(27065987806868645, 2**58)
    return F(32, 29)*(fair-F(3, 32)-F(59, 4*(copies-1))-9*eta)


class OuterGame:
    """The original occurrence-weighted proper five-occurrence clause–variable game."""

    def __init__(self, rows):
        self.rows = tuple(map(tuple, rows))
        self.scopes = [tuple(sorted(map(abs, r))) for r in self.rows]
        self.neighbors = defaultdict(list)
        self.allowed = []
        for c, (row, scope) in enumerate(zip(self.rows, self.scopes)):
            if len(scope) != 3 or len(set(scope)) != 3 or not scope[0]:
                raise ValueError("expected proper ternary clauses")
            signs = {abs(v): v < 0 for v in row}
            forbidden = sum(int(signs[v]) << j for j, v in enumerate(scope))
            self.allowed.append(set(range(8))-{forbidden})
            for j, v in enumerate(scope):
                self.neighbors[v].append((c, j))
        if not self.neighbors or any(len(s) != 5 for s in self.neighbors.values()):
            raise ValueError("each original site must occur five times")

    def project_prefix(self, law, length, next_label=False, required_tail=None):
        """Sum the repeated strategy over the unqueried labels and project the first positions."""
        result = defaultdict(Counter)
        for questions, outcomes in law.items():
            suffix = questions[length+int(next_label):]
            if required_tail is not None and suffix != required_tail:
                continue
            for indices in product(range(3), repeat=length):
                variables = tuple(self.scopes[c][i] for c, i in zip(questions, indices))
                for labels, mass in outcomes.items():
                    bits = tuple((label >> j) & 1 for label, j in zip(labels, indices))
                    omega = variables, bits
                    if next_label:
                        result[questions[length], omega][labels[length]] += mass
                    else:
                        result[suffix][omega] += mass
        scale = 5**length
        for counts in result.values():
            for key in counts:
                counts[key] = F(counts[key])/scale
        return result

    def pure_slices(self, mixed):
        """Maximize each nonnegative vector block at fixed per-clause mass."""
        by_omega = defaultdict(dict)
        for (c, omega), weights in mixed.items():
            by_omega[omega][c] = weights
        slices = []
        for options in by_omega.values():
            loads = Counter()
            for c, weights in options.items():
                for label, mass in weights.items():
                    for j, v in enumerate(self.scopes[c]):
                        loads[v, (label >> j) & 1] += mass
            selected = {}
            for c, weights in options.items():
                scope = self.scopes[c]
                for label, mass in weights.items():
                    for j, v in enumerate(scope):
                        loads[v, (label >> j) & 1] -= mass
                best = max(sorted(weights),
                           key=lambda label: sum(loads[v, (label >> j) & 1]
                                                 for j, v in enumerate(scope)))
                total = sum(weights.values())
                for j, v in enumerate(scope):
                    loads[v, (best >> j) & 1] += total
                if total:
                    selected[c] = (best, total*total)
            slices.append(selected)
        return slices

    def pure_repeated(self, law):
        """Make one legal choice per repeated right question and one per variable tuple."""
        u = len(next(iter(law)))
        scale = 5**u
        loads = self.project_prefix(law, u)[()]
        right = {}
        for questions, outcomes in law.items():
            entries = defaultdict(list)
            for indices in product(range(3), repeat=u):
                variables = tuple(self.scopes[c][j] for c, j in zip(questions, indices))
                for labels, mass in outcomes.items():
                    bits = tuple((a >> j) & 1 for a, j in zip(labels, indices))
                    entries[labels].append((variables, bits))
                    loads[variables, bits] -= F(mass)/scale
            best = max(sorted(entries), key=lambda y: sum(loads[key] for key in entries[y]))
            for key in entries[best]:
                loads[key] += F(1, scale)
            right[questions] = best
        left = {}
        joint = F(0)
        for (variables, bits), mass in sorted(loads.items()):
            if variables not in left or mass > loads[variables, left[variables]]:
                left[variables] = bits
            joint += mass*mass
        count = len(self.neighbors)**u
        agreement = sum(loads[q, a] for q, a in left.items())/count
        return left, right, agreement, joint/count

    def race(self, slices, cap):
        """Derandomize the first common threshold hit at each neighboring clause pair."""
        masses = Counter()
        atoms = []
        for selected in slices:
            previous = 0
            for level in sorted({w for _, w in selected.values()}):
                atoms.append((level-previous, {c: a for c, (a, w) in selected.items() if w >= level}))
                previous = level
            for c, (_, w) in selected.items():
                masses[c] += w
        for c in range(len(self.rows)):
            gap = cap-masses[c]
            if gap < 0:
                raise ArithmeticError("the fixed-tail norm does not dominate this clause")
            if gap:
                atoms.append((gap, {c: min(self.allowed[c])}))
        edges = [(c, j, d, k) for choices in self.neighbors.values()
                 for c, j in choices for d, k in choices]
        coverage, good = [0]*len(edges), [0]*len(edges)
        touched = []
        for weight, record in atoms:
            events = []
            for i, (c, j, d, k) in enumerate(edges):
                if c not in record and d not in record:
                    continue
                ok = c in record and d in record and ((record[c] >> j) ^ (record[d] >> k)) & 1 == 0
                coverage[i] += weight
                good[i] += weight*ok
                events.append((i, int(ok)))
            touched.append(events)
        expected = [F(a, b) for a, b in zip(good, coverage)]
        unresolved = set(range(len(edges)))
        labels = {}
        certified = 0
        while unresolved:
            best = chosen = None
            for j, events in enumerate(touched):
                remaining = [(e, ok) for e, ok in events if e in unresolved]
                if not remaining:
                    continue
                change = sum(ok-expected[e] for e, ok in remaining)
                if best is None or change > best:
                    best, chosen = change, j
            if best is None or best < 0:
                raise ArithmeticError("shared threshold race decreased its expected score")
            for c, label in atoms[chosen][1].items():
                labels.setdefault(c, label)
            for edge, ok in touched[chosen]:
                if edge in unresolved:
                    certified += ok
                    unresolved.remove(edge)
        assert certified >= sum(expected) and len(labels) == len(self.rows)
        agreement = F(sum(((labels[c] >> j) ^ (labels[d] >> k)) & 1 == 0
                          for c, j, d, k in edges), len(edges))
        word = {v: int(sum((labels[c] >> j) & 1 for c, j in pairs) >= 3)
                for v, pairs in self.neighbors.items()}
        return word, loss(self.rows, word), agreement, F(certified, len(edges))

    def round_repeated(self, law):
        """Return a scored old bit word from an explicit, possibly correlated repeated strategy."""
        if not law:
            raise ValueError("the repeated clause strategy is empty")
        u = len(next(iter(law)))
        m = len(self.rows)
        if u < 1 or len(law) != m**u:
            raise ValueError("supply every ordered repeated question on the selected copy tags")
        for questions, outcomes in law.items():
            if len(questions) != u or any(not 0 <= c < m for c in questions):
                raise ValueError("invalid repeated clause indices")
            if sum(outcomes.values()) != 1:
                raise ValueError("each question must have probability one")
            for labels, mass in outcomes.items():
                if len(labels) != u or mass < 0 or any(a not in self.allowed[c]
                                                      for c, a in zip(questions, labels)):
                    raise ValueError("every answer must satisfy its own original clauses")
        values, tails = [F(1)], [()]
        n = len(self.neighbors)
        for j in range(1, u+1):
            projected = self.project_prefix(law, j)
            norms = {s: sum(x*x for x in counts.values()) / n**j for s, counts in projected.items()}
            tail = max(sorted(norms), key=norms.get)
            values.append(norms[tail])
            tails.append(tail)
        j = max(range(1, u+1), key=lambda i: values[i]/values[i-1])
        mixed = self.project_prefix(law, j-1, next_label=True, required_tail=tails[j])
        result = self.race(self.pure_slices(mixed), values[j-1]*n**(j-1))
        return result, values, j


def decode_shared_tables(rows, right, tagged_questions):
    """Choose a public tag tuple and decode its exact repeated member law.

    Each tag entry maps the ordered old clause indices to (scope, points).
    Points maps full-mask point IDs to tuples of legal local clause assignments.
    Folded addresses are shared across every question with that same scope.
    """
    game = OuterGame(rows)
    best = selected_law = None
    members = {}
    for tags, questions in tagged_questions.items():
        law = {}
        for q, (scope, points) in questions.items():
            if len(set(points.values())) != len(points):
                raise ValueError("each point must name a distinct assignment tuple")
            ids = tuple(sorted(points))
            key = scope, ids
            if key not in members:
                _, members[key] = read_named_table(right, scope, ids)
            law[q] = {points[i]: mass for i, mass in members[key].items()}
        result, norms, step = game.round_repeated(law)
        if best is None or norms[-1] > best[1][-1]:
            best = result, norms, step, tags
            selected_law = law
    if best is None:
        raise ValueError("at least one ordered tuple of copy tags is required")
    return (*best, game.pure_repeated(selected_law))


def decode_compact_word(printed, word, ordinary_rows, inherited_stars, replicas, layers,
                        right_names, old_clauses, tagged_questions):
    """Read a passing physical word with its public compiler dictionary."""
    raw, actual, best, reports = undo_native_copies(
        printed, word, ordinary_rows, inherited_stars, replicas, layers)
    shared = {}
    for v, (scope, mask, switch) in right_names.items():
        if v in raw:
            answer = raw[v] ^ switch
            if shared.setdefault((scope, mask), answer) != answer:
                raise ValueError("inconsistent names for one canonical address")
    return decode_shared_tables(old_clauses, shared, tagged_questions), (actual, best, reports)
