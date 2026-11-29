"""Simulate a fully robust table bit from certifying address lists at explicit references."""

from collections import Counter


def prefix_list(address_bits, keep):
    """keep(prefix, depth) accepts all heavy prefixes and rejects all light ones."""
    prefixes = [0]
    for depth in range(1, address_bits + 1):
        prefixes = [child for prefix in prefixes
                    for child in (2 * prefix, 2 * prefix + 1) if keep(child, depth)]
    return tuple(prefixes)


def sample_list(draw, sample_count, inverse_threshold):
    """Ignore null slots. Keep sites seen at least half their guaranteed frequency."""
    counts = Counter(draw() for _ in range(sample_count))
    return tuple(sorted(site for site, hits in counts.items() if site is not None
                        and 2 * inverse_threshold * hits >= sample_count))


def simulate(reference_value, reference_cover, read, block_bound):
    """Return the distinguished output, the actual reads, and the reference rounds.

    Each reference has exactly the already observed ones. It is legal for either
    label to occur on consecutive rounds. The cover may include previous reads.
    """
    observed = {}
    positives = set()
    failures = Counter()
    rounds = []
    for _ in range(2 * block_bound + 1):
        reference = frozenset(positives)
        sign = reference_value(reference)
        fresh = sorted(set(reference_cover(reference)).difference(observed))
        disagreements = []
        for site in fresh:
            answer = bool(read(site))
            observed[site] = answer
            if answer:
                positives.add(site)
            if answer != (site in reference):
                disagreements.append(site)
        rounds.append((reference, sign, tuple(fresh), tuple(disagreements)))
        if not disagreements:
            return sign, tuple(observed.items()), tuple(rounds)
        failures[sign] += 1
        if failures[sign] > block_bound:
            return sign, tuple(observed.items()), tuple(rounds)
    # This fallback bounds running time even after an erroneous sampled reference.
    return failures.most_common(1)[0][0], tuple(observed.items()), tuple(rounds)
