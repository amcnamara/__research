"""Recover a verified oracle witness from classical reads of a sample of rows."""

from functools import cache


class Unread(Exception):
    """The next Boolean address on a deterministic computation path."""


def checked_leaves(run, observed):
    """Enumerate terminal transcripts extending a consistent partial table."""
    path = dict(observed)

    def read(site):
        if site not in path:
            raise Unread(site)
        return path[site]

    def visit():
        try:
            result = run(read)
        except Unread as missing:
            site = missing.args[0]
            for value in (0, 1):
                path[site] = value
                yield from visit()
            del path[site]
        else:
            yield result, dict(path)

    yield from visit()


def force_name(observed, names, verifier):
    for name in names:
        if all(accept for accept, _ in checked_leaves(lambda read: verifier(name, read), observed)):
            return name
    return None


def residual_policy(domain, observed, names, verifier, budget):
    """Find a depth-b tree that returns a valid name on every remaining table."""
    names = tuple(names)

    @cache
    def choose(known, remaining):
        partial = dict(known)
        name = force_name(partial, names, verifier)
        if name is not None:
            return ("return", name)
        if remaining:
            for site in domain:
                if site in partial:
                    continue
                left = choose(tuple(sorted((*known, (site, 0)))), remaining - 1)
                if left is None:
                    continue
                right = choose(tuple(sorted((*known, (site, 1)))), remaining - 1)
                if right is not None:
                    return ("read", site, left, right)
        return None

    return choose(tuple(sorted(observed.items())), budget)


def collect_rows(seeds, printer, read):
    observed = {}

    def measured(site):
        if site not in observed:
            observed[site] = read(site)
        return observed[site]

    for seed in seeds:
        printer(seed, measured)
    return observed


def decode_policy(policy, read):
    while policy[0] == "read":
        _, site, left, right = policy
        policy = right if read(site) else left
    return policy[1]
