"""Recognize OR pairs in mixed printed packets and construct separated three-pair stars."""

from collections import defaultdict
from dataclasses import dataclass


@dataclass(frozen=True)
class OrdinaryPair:
    clauses: tuple
    shared: int
    sites: tuple


def printed_terms(clauses):
    """A single forbidden corner represents OR; four same-parity corners represent XOR."""
    scopes = defaultdict(list)
    for clause in clauses:
        ordered = tuple(sorted(clause, key=abs))
        scope = tuple(map(abs, ordered))
        if len(scope) != 3 or len(set(scope)) != 3 or 0 in scope:
            raise ValueError("expected proper ternary clauses")
        scopes[scope].append(ordered)
    ordinary, xor_rows = [], []
    for scope, packet in sorted(scopes.items()):
        if len(packet) == 1:
            ordinary.append(packet[0])
            continue
        parities = {sum(v < 0 for v in row) % 2 for row in packet}
        if len(packet) != 4 or len(set(packet)) != 4 or len(parities) != 1:
            raise ValueError("invalid four-corner XOR packet")
        xor_rows.append((scope, 1 ^ parities.pop()))
    by_site = defaultdict(list)
    for i, literals in enumerate(ordinary):
        for variable in map(abs, literals):
            by_site[variable].append(i)
    pairs = []
    for i, literals in enumerate(ordinary):
        touched = [(v, by_site[v]) for v in map(abs, literals) if len(by_site[v]) != 1]
        if len(touched) != 1 or len(touched[0][1]) != 2:
            raise ValueError("ordinary clauses must form disjoint overlapping pairs")
        shared, indices = touched[0]
        if indices[0] == i:
            other = ordinary[indices[1]]
            sites = tuple(sorted(set(map(abs, literals + other))))
            pairs.append(OrdinaryPair((literals, other), shared, sites))
    return tuple(pairs), tuple(xor_rows)


def local_losses(clauses, sites):
    positions = {v: i for i, v in enumerate(sites)}
    tests = [tuple((positions[abs(v)], v < 0) for v in clause) for clause in clauses]
    return tuple(sum(all(((word >> i) & 1) == negative for i, negative in row) for row in tests)
                 for word in range(1 << len(sites)))


def fourier_loss_counts(clauses, sites):
    """Integer coefficients by local loss, including signed collisions within a pair."""
    losses = local_losses(clauses, sites)
    rows = []
    for mask in range(len(losses)):
        coeff = [0] * (len(clauses) + 1)
        for word, loss in enumerate(losses):
            coeff[loss] += (-1)**((word & mask).bit_count())
        rows.append(tuple(coeff))
    return tuple(rows)


@dataclass(frozen=True)
class Star:
    center: int
    arms: tuple
    hosts: tuple
    tips: tuple


def pack_stars(rows, limit):
    """Each core arm meets its retained center at the unshared tip of a new pair."""
    rows = tuple(tuple(row) for row in rows)
    incidence = defaultdict(set)
    for i, row in enumerate(rows):
        if len(row) != 3 or len(set(row)) != 3:
            raise ValueError("core rows must be proper ternaries")
        for v in row:
            incidence[v].add(i)
    blocked, stars = set(), []
    for i, tips in enumerate(rows):
        if len(stars) >= limit:
            break
        if i in blocked:
            continue
        used, arms, hosts = set(tips), [], []
        for tip in tips:
            for other in sorted(incidence[tip] - {i}):
                extra = set(rows[other]) - {tip}
                if extra.isdisjoint(used):
                    arms.append(other)
                    hosts.append(min(extra))
                    used.update(extra)
                    break
        if len(arms) != 3:
            continue
        stars.append(Star(i, tuple(arms), tuple(hosts), tips))
        # Distances here count steps between rows sharing a variable.
        frontier = {i}
        neighborhood = set(frontier)
        for _ in range(4):
            frontier = {j for old in frontier for v in rows[old] for j in incidence[v]} - neighborhood
            neighborhood.update(frontier)
        blocked.update(neighborhood)
    return tuple(stars)


def attach_private_rows(core_rows, stars, leaf_count):
    core_rows = tuple(tuple(row) for row in core_rows)
    vertices = sorted({v for row in core_rows for v in row})
    hosts = [v for star in stars for v in star.hosts]
    used = set(hosts)
    if len(used) != len(hosts) or not len(hosts) <= leaf_count <= len(vertices):
        raise ValueError("invalid number of distinct private hosts")
    hosts.extend(v for v in vertices if v not in used)
    first = max(vertices) + 1
    leaves = tuple((v, first + 2*i, first + 2*i + 1) for i, v in enumerate(hosts[:leaf_count]))
    pairs = tuple((arm, len(core_rows) + 3*j + k)
                  for j, star in enumerate(stars) for k, arm in enumerate(star.arms))
    return core_rows + leaves, pairs


def mixed_clauses(rows, pairs, signs, forbidden):
    """Keep four clauses at each retained row and print the specified single corners elsewhere."""
    removed = {i for pair in pairs for i in pair}
    if set(forbidden) != removed:
        raise ValueError("supply one three-bit forbidden corner at each replacement")
    clauses = []
    for i, scope in enumerate(rows):
        if i in removed:
            if not 0 <= forbidden[i] < 8:
                raise ValueError("an OR forbidden corner needs three bits")
            corners = (forbidden[i],)
        else:
            sign = (signs >> i) & 1
            corners = (x for x in range(8) if x.bit_count() % 2 != sign)
        clauses.extend(tuple(-v if corner >> j & 1 else v for j, v in enumerate(scope))
                       for corner in corners)
    return clauses
