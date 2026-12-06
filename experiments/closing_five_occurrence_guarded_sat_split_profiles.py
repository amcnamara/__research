"""Finite inductive certificate for guarded four-request splits at physical cap four."""

from itertools import combinations


# Each digit in a word is twice the number of requests, less one for a used
# conjunction. A completed leaf has rank at least seven and leaves the profile.
BASIS = tuple(tuple(map(int, word)) for word in (
    "0", "14", "166", "23", "246", "2566", "26666", "334", "3366",
    "3456", "34666", "35555", "356666", "3666666", "4455", "44566",
    "446666", "455566", "4556666", "45666666", "466666666", "5555566",
    "55556666", "555666666", "5566666666", "56666666666", "666666666666",
))


def dominates(easier, harder):
    """Embed all unfinished leaves of the easier formula into harder leaves."""
    return len(easier) <= len(harder) and all(a >= b for a, b in zip(easier, harder))


def residuals(profile, count, protected):
    allowed = [i for i, rank in enumerate(profile) if not protected or rank % 2 == 0]
    for chosen in combinations(allowed, count):
        updated = list(profile)
        for i in chosen:
            updated[i] += 1 if protected else 2
        yield tuple(sorted(rank for rank in updated if rank < 7))


def split_certificate():
    """Check every pair of boundary profiles, with every legal set of selected leaves."""
    assert (0,) in BASIS and () not in BASIS
    assert all(tuple(sorted(p)) == p for p in BASIS)
    assert all(not dominates(p, q) for p in BASIS for q in BASIS if p != q)
    sides = {
        (count, protected): {residual for p in BASIS for residual in residuals(p, count, protected)}
        for count in range(1, 5) for protected in (False, True)
    }
    joined = set()
    transitions = 0
    for ordinary in range(1, 5):
        for other in range(1, 6 - ordinary):
            for protected in (False, True):
                largest = other + (ordinary + 1) // 2 if protected else ordinary + other
                if largest > 4:
                    continue
                for left in sides[ordinary, False]:
                    for right in sides[other, protected]:
                        joined.add(tuple(sorted(left + right)))
                        transitions += 1
    for p in joined:
        assert any(dominates(q, p) for q in BASIS), p
    return len(BASIS), transitions, len(joined)


if __name__ == "__main__":
    print("basis profiles, joined residual pairs, distinct join profiles:", *split_certificate())
