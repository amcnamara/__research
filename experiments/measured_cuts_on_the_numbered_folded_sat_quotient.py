"""Price deleted signed quartets and lift a fitted coherent word on a numbered SAT print."""

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction

from weak_starts_from_the_signed_pivot_pair_quotient import (
    minimum_coherent_word, received_pivot_quotient, score_native_orientations,
    signed_type_counts,
)


@dataclass
class CutFit:
    word: dict
    internal_loss: int
    cut_weight: int
    excluded_weight: int
    measured_loss: int
    pieces: tuple
    before_orientation: int | None = None
    fixed_loss: int | None = None
    mobile_weight: int = 0

    @property
    def certificate(self):
        return self.internal_loss + self.cut_weight + self.excluded_weight


def light_ball(scopes, limit):
    """Minimize boundary weight / degree volume over affordable balls at a heaviest site."""
    incident = defaultdict(set)
    degree = Counter()
    for scope, weight in scopes.items():
        for v in scope:
            incident[v].add(scope)
            degree[v] += weight
    root = min(degree, key=lambda v: (-degree[v], v))
    ball, frontier, touched = set(), {root}, set()
    best = None
    while frontier and len(ball) + len(frontier) <= limit:
        ball.update(frontier)
        for v in frontier:
            touched.update(incident[v])
        crossing = [s for s in touched if any(v not in ball for v in s)]
        boundary = sum(scopes[s] for s in crossing)
        volume = sum(degree[v] for v in ball)
        key = Fraction(boundary, volume), -len(ball)
        if best is None or key < best[0]:
            best = key, frozenset(ball), frozenset(touched)
        frontier = {v for s in crossing for v in s if v not in ball}
    return best[1:]


@dataclass
class CutPartition:
    pieces: list
    tables: list
    cut_weight: int
    excluded_weight: int

    @property
    def deleted(self):
        return self.cut_weight + self.excluded_weight


def cut_partition(counts, limit, excluded=(), threshold=0):
    """Find disjoint balls after charging the selected sites and low-weight scope levels."""
    if type(limit) is not int or limit < 1:
        raise ValueError("expected a positive site limit")
    excluded = set(excluded)
    residual = {}
    excluded_weight = cut_weight = 0
    for scope, weights in counts.items():
        if (len(scope) != 4 or len(set(scope)) != 4 or
                any(b not in (0, 1) or type(w) is not int or w < 0 for b, w in weights.items()) or
                not sum(weights.values())):
            raise ValueError("expected positive mass on a signed quartet")
        if excluded.intersection(scope):
            excluded_weight += sum(weights.values())
        elif sum(weights.values()) <= threshold:
            cut_weight += sum(weights.values())
        else:
            residual[scope] = sum(weights.values())
    pieces, tables = [], []
    while residual:
        ball, touched = light_ball(residual, limit)
        inside = {}
        for scope in touched:
            weight = residual.pop(scope)
            if all(v in ball for v in scope):
                inside[scope] = counts[scope]
            else:
                cut_weight += weight
        pieces.append(ball)
        tables.append(inside)
    return CutPartition(pieces, tables, cut_weight, excluded_weight)


def fit_partition(counts, partition):
    word = {v: 0 for scope in counts for v in scope}
    internal_loss = 0
    for ball, table in zip(partition.pieces, partition.tables):
        local, failures = minimum_coherent_word(table, 1 << len(ball))
        word.update(local)
        internal_loss += failures
    measured = sum(weights.get(1 ^ (sum(word[v] for v in scope) % 2), 0)
                   for scope, weights in counts.items())
    result = CutFit(word, internal_loss, partition.cut_weight, partition.excluded_weight,
                    measured, tuple(partition.pieces))
    if not internal_loss <= measured <= result.certificate:
        raise ArithmeticError("cut charge disagrees with the signed input rows")
    return result


def orient_cut_pieces(counts, fit):
    """Choose whole-piece flips on the last odd piece of each still-mobile quartet."""
    piece_of = {v: i for i, piece in enumerate(fit.pieces) for v in piece}
    pieces = list(fit.pieces)
    for v in sorted(fit.word.keys() - piece_of.keys()):
        piece_of[v] = len(pieces)
        pieces.append((v,))
    ending = defaultdict(list)
    fixed_loss = mobile_weight = 0
    for scope, weights in counts.items():
        hits = Counter(piece_of[v] for v in scope)
        odd = [i for i, n in hits.items() if n % 2]
        parity = sum(fit.word[v] for v in scope) % 2
        if odd:
            ending[max(odd)].append((scope, weights))
            mobile_weight += sum(weights.values())
        else:
            fixed_loss += weights.get(1 ^ parity, 0)
    word = fit.word.copy()
    achieved = fixed_loss
    for i, piece in enumerate(pieces):
        costs = [0, 0]
        for scope, weights in ending[i]:
            parity = sum(word[v] for v in scope) % 2
            costs[0] += weights.get(1 ^ parity, 0)
            costs[1] += weights.get(parity, 0)
        if costs[1] < costs[0]:
            for v in piece:
                word[v] ^= 1
        achieved += min(costs)
    if achieved > fit.measured_loss:
        word, achieved = fit.word, fit.measured_loss
    if achieved > min(fit.certificate, fixed_loss + mobile_weight//2):
        raise ArithmeticError("piece orientations missed their measured bound")
    return replace(fit, word=word, measured_loss=achieved, before_orientation=fit.measured_loss,
                   fixed_loss=fixed_loss, mobile_weight=mobile_weight)


def fit_measured_cuts(counts, limit, excluded=(), *, orient=True):
    """Choose a measured cut before enumerating any assignments inside its pieces."""
    candidates = [cut_partition(counts, limit, excluded)]
    levels = Counter()
    for weights in counts.values():
        weight = sum(weights.values())
        levels[weight] += weight
    total = sum(levels.values())
    spent = threshold = 0
    for weight, mass in sorted(levels.items()):
        if 128*(spent + mass) > total:
            break
        threshold = weight
        spent += mass
    if threshold:
        candidates.append(cut_partition(counts, limit, excluded, threshold))
    cheapest = min(plan.deleted for plan in candidates)
    # A vanishing fraction of extra rows can substantially reduce the actual enumeration.
    allowance = total // (2048 + total.bit_length())
    affordable = (plan for plan in candidates if plan.deleted <= cheapest + allowance)
    selected = min(affordable, key=lambda plan: (max(map(len, plan.pieces), default=0), plan.deleted))
    fit = fit_partition(counts, selected)
    return orient_cut_pieces(counts, fit) if orient else fit


def numbered_cut_word(printed, *, received_marks=None, ordered_pivots=None, state_power=3, orient=True):
    """Recover the paired quotient, fit a coherent word, and score both exterior orientations."""
    if type(state_power) is not int or state_power < 1:
        raise ValueError("expected a positive enumeration exponent")
    printed = tuple(printed)
    rows, decorated, mapping, checks, records, coordinates = received_pivot_quotient(
        printed, received_marks, ordered_pivots)
    names = checks.sampler.names
    counts = signed_type_counts(coordinates, records)
    limit = state_power * (max(2, len(records)).bit_length() - 1)
    fit = fit_measured_cuts(counts, limit, orient=orient)
    exterior = {v: fit.word.get(coordinates[v][0], 0) ^ coordinates[v][1] for v in names}
    if sum(checks.profile(exterior).values()) != fit.measured_loss:
        raise ArithmeticError("lifted site gauges changed the measured loss")
    costs, words = score_native_orientations(printed, rows, decorated, mapping, checks, exterior)
    return fit, costs, words
