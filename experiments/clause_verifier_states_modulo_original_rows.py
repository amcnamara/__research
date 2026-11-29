"""Complete row-addressed verifier, provisional states, and all-pass Boolean circuit images."""

from composed_degree_of_shared_boolean_gates import add, gate_image, multiply, raw_names, row_failure, value
from row_addressed_permutations_and_toggle_cancellation import row_implications


def verifier_layers(checks):
    layers = []
    for row in checks:
        assert len(row) == len(set(map(abs, row))) == 3
        for i, literal in enumerate(row):
            site = abs(literal)-1
            seen = 1 if i < 2 else 0
            on_true, on_false = (1, 0) if i < 2 else (0, 2)
            zero, one = (on_false, on_true) if literal > 0 else (on_true, on_false)
            layer = [(site, zero, one), (site, seen, seen), (site, 2, 2)]
            layers.append((len(layers)-1 if layers else None, layer))
    return layers


def print_verifier(old_count, checks):
    layers = verifier_layers(checks)
    rows, addresses = row_implications(old_count, 3, layers, 0)
    return rows, addresses, layers


def provisional_verifier(old, checks, prime):
    one = {0: 1}
    images = [*old, one, {}, {}]
    for row in checks:
        unseen = one
        for i, literal in enumerate(row):
            unseen = multiply(unseen, row_failure(old, (literal,), prime), prime) if i < 2 else one
            images.extend((unseen, add(one, unseen, prime, -1), {}))
    return images


def clause_flags(checks):
    gates = []
    for row in checks:
        parents = tuple(abs(l)-1 for l in row)
        forbidden = sum(int(l < 0) << i for i, l in enumerate(row))
        gates.append((parents, 255 ^ (1 << forbidden)))
    return gates


def all_pass_images(old, checks, downstream, prime):
    images = [*old, *[{0: 1} for _ in checks]]
    for parents, table in downstream:
        images.append(gate_image([images[v] for v in parents], table, prime))
    return images


def gated_old_inputs(old_count, flag_count, flag, sites, circuit):
    """Feed an unrestricted circuit raw sites masked off when the designated clause passes."""
    gates = []
    local = []
    for site in sites:
        local.append(old_count+flag_count+len(gates))
        gates.append(((old_count+flag, site), 4))  # NOT pass AND site.
    for parents, table in circuit:
        addr = old_count+flag_count+len(gates)
        gates.append((tuple(local[v] for v in parents), table))
        local.append(addr)
    return gates, local


def local_multipliers(site_count, clauses, target, prime):
    """A degree-site_count certificate for a local polynomial zero on the satisfying words."""
    if any(mask >> site_count for mask in target) or any(
            not 1 <= abs(lit) <= site_count for row in clauses for lit in row):
        raise ValueError("all sites of the target and its old clauses must lie in the local cube")
    old = raw_names(site_count)
    multipliers = [{} for _ in clauses]
    for word in range(1 << site_count):
        coefficient = value(target, word, prime)
        if not coefficient:
            continue
        index = next((i for i, row in enumerate(clauses)
                      if all((word >> (abs(l)-1) & 1) == int(l < 0) for l in row)), None)
        if index is None:
            raise ValueError("nonzero target on a local satisfying word")
        sites = {abs(l)-1 for l in clauses[index]}
        remaining_corner = tuple(-(j+1) if word >> j & 1 else j+1 for j in range(site_count) if j not in sites)
        multiplier = row_failure(old, remaining_corner, prime)
        multipliers[index] = add(multipliers[index], multiplier, prime, coefficient)
    return multipliers
