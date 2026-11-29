"""Check parity-preserving signing completions by complete finite enumeration."""

from itertools import combinations, product


def weight(mask):
    return bin(mask).count("1")


def check_frozen_rows():
    original = tuple(range(8))
    choices = [[x for x in original if weight(x ^ f) % 2 == 0] for f in original]
    full = (1 << len(original)) - 1
    nearest = [9] * (full + 1)
    antipodal = [False] * (full + 1)
    sign_distance = 25
    total = 0
    for forbidden in product(*choices):
        total += 1
        survivors = set(original).difference(forbidden)
        if not survivors:
            continue
        changed = sum(1 << i for i, f in enumerate(forbidden) if f != i)
        same = full ^ changed
        nearest[same] = min(nearest[same], weight(changed))
        antipodal[same] |= any((w ^ 7) in survivors for w in survivors)
        sign_distance = min(sign_distance, sum(weight(f ^ i) for i, f in enumerate(forbidden)))

    # A completion agreeing on a superset also agrees on the requested subset.
    for i in original:
        for mask in range(full + 1):
            if not mask & (1 << i):
                other = mask | (1 << i)
                nearest[mask] = min(nearest[mask], nearest[other])
                antipodal[mask] |= antipodal[other]
    for mask in range(full + 1):
        witnesses = [w for w in original if not mask & (1 << w)]
        assert nearest[mask] == min((original.count(w) for w in witnesses), default=9)
        assert antipodal[mask] == any((w ^ 7) in witnesses for w in witnesses)
    assert total == 65536 and nearest[0] == 1 and sign_distance == 2
    return total, len(nearest)


def check_overlapping_tree():
    scopes = [(0, 1, 2), (2, 3, 4), (4, 5, 6)]
    restrictions = [[sum(((word >> v) & 1) << j for j, v in enumerate(row))
                     for row in scopes] for word in range(128)]
    checks = 0
    for corners in product(range(8), repeat=len(scopes)):
        for nread in range(len(scopes) + 1):
            for read in combinations(range(len(scopes)), nread):
                word = next(x for x in restrictions
                            if all((x[i] ^ corners[i]) not in (0, 7) for i in read))
                count = 1
                for i, f in enumerate(corners):
                    if i not in read:
                        count *= sum(weight(g ^ f) % 2 == 0 and
                                     (g ^ word[i]) not in (0, 7) for g in range(8))
                assert count == 3 ** (len(scopes) - nread)
                checks += 1
    return checks


def check_transcript_likelihoods():
    tree = [(0, 1, 2), (2, 3, 4), (4, 5, 6)]
    ring = [(0, 1, 3), (1, 2, 4), (2, 0, 5)]
    verified = 0
    for scopes, nsites, is_ring in [(tree, 7, False), (ring, 6, True)]:
        restrictions = [[sum(((w >> v) & 1) << j for j, v in enumerate(row))
                         for row in scopes] for w in range(1 << nsites)]
        for corners in product(range(8), repeat=len(scopes)):
            good = sum(all((bits ^ f) not in (0, 7) for bits, f in zip(word, corners))
                       for word in restrictions)
            numerator = 27
            if is_ring:
                cycle_parity = sum(weight(f & 3) for f in corners) % 2
                numerator -= (-1) ** cycle_parity
            assert 64 * good == (1 << nsites) * numerator
            verified += 1
    return verified


if __name__ == "__main__":
    signings, masks = check_frozen_rows()
    print(f"{signings} complete signings, {masks} frozen sets, "
          f"{check_overlapping_tree()} signed tree transcripts")
    print(f"{check_transcript_likelihoods()} exact forest and ring likelihoods")
