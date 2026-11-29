"""Verified reference search for total relations with bounded witness multiplicity."""

from dataclasses import dataclass


@dataclass(frozen=True)
class CompatibleWitnesses:
    """These names all verify on every table extending the displayed overwrites."""

    names: tuple
    overwrites: tuple


def solve(propose, verify, membership, width, multiplicity, attempts=1, *, certify_excess=False):
    """Return a checked witness, actual observations, and its accepting-path history.

    propose sees only an explicit positive reference. verify(witness, lookup) is
    deterministic. None indicates that the capped reference search failed. With
    a Las Vegas reference procedure a single attempt per round suffices.
    """
    observations = {}
    rounds = []
    color_classes = {}
    for _ in range(multiplicity * width + 1):
        reference = frozenset(i for i, bit in observations.items() if bit)
        for _ in range(attempts):
            witness = propose(reference)
            if witness is None:
                continue
            path = {}

            def lookup(i):
                answer = i in reference
                path[i] = answer
                return answer

            if verify(witness, lookup):
                break
        else:
            return None, tuple(observations.items()), tuple(rounds)
        if len(path) > width:
            raise ValueError("the reference verifier exceeded its distinct-read bound")
        fresh = tuple(i for i in path if i not in observations)
        if certify_excess and fresh:
            color = first_color(path, color_classes)
            group = color_classes.setdefault(color, [])
            group.append((witness, path))
            if len(group) > multiplicity:
                combined = {i: bit for _, partial in group for i, bit in partial.items()}
                result = CompatibleWitnesses(tuple(w for w, _ in group), tuple(combined.items()))
                return result, tuple(observations.items()), tuple(rounds)
        for i in fresh:
            observations[i] = bool(membership(i))
        matched = all(observations[i] == expected for i, expected in path.items())
        rounds.append((witness, tuple(path.items()), fresh, matched))
        if matched:
            return witness, tuple(observations.items()), tuple(rounds)
    raise ValueError("the table family exceeds the claimed witness multiplicity")


def first_color(path, classes):
    for color in range(1, len(classes) + 2):
        if all(all(i not in other or other[i] == bit for i, bit in path.items())
               for _, other in classes.get(color, ())):
            return color
    raise AssertionError("an unused color always exists")


def color_acceptances(rounds):
    """Compute a certificate of the triangular read bound from the observed history."""
    colors = []
    classes = {}
    for witness, entries, _, _ in rounds:
        current = dict(entries)
        color = first_color(current, classes)
        classes.setdefault(color, []).append((witness, current))
        colors.append(color)
    return tuple(colors)
