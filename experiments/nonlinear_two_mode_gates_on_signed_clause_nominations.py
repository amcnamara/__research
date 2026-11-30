"""Print two high-arity nomination choices with nonlinear gates and a three-literal quotient."""

from collections import defaultdict
from itertools import combinations, product

from fork_trees_for_signed_horn_matching_regions import AND, EXACT_ONE, FORK, Circuit
from monotone_predicates_in_two_use_signed_horn_regions import reject_signal


EQUAL_THREE = 129


def equal_ports(circuit, places):
    if len(places) < 2:
        return
    if len(places) == 2:
        circuit.put((*places, circuit.fresh()), EQUAL_THREE)
        return
    head = places[0]
    for v in places[1:-2]:
        after = circuit.fresh()
        circuit.put((head, v, after), EQUAL_THREE)
        head = after
    circuit.put((head, *places[-2:]), EQUAL_THREE)


def merge_bank(circuit, leaves, *, exact):
    if len(leaves) == 1:
        return leaves[0]
    middle = len(leaves)//2
    a = merge_bank(circuit, leaves[:middle], exact=exact)
    b = merge_bank(circuit, leaves[middle:], exact=exact)
    root = circuit.fresh()
    circuit.put((-root, -a, -b), AND if exact else FORK)
    return root


def nonlinear_nominations(formula):
    circuit = Circuit()
    options = []
    banks = defaultdict(lambda: ([], []))
    for row in formula:
        if not 1 <= len(row) <= 3 or not all(row):
            raise ValueError("expected one to three nonzero literals per request")
        sites = [circuit.fresh() for _ in range(3)]
        circuit.put(sites, EXACT_ONE)
        options.append(sites)
        for lit, site in zip(row, sites):
            banks[abs(lit)][int(lit < 0)].append(site)
        for site in sites[len(row):]:
            reject_signal(circuit, site)
    for positive, negative in banks.values():
        if not positive or not negative:
            continue
        first, second = sorted((positive, negative), key=len, reverse=True)
        yes = merge_bank(circuit, first, exact=True)
        no = merge_bank(circuit, second, exact=False)
        circuit.put((yes, -no, circuit.fresh()), FORK)
    return circuit.tables, options


def guarded_complete_pairs(size, *, opposed=False):
    """Every guard is forced low and every quadratic site occurs in both signs with every guard partner."""
    if size < 3:
        raise ValueError("three distinct guards are used by each final request")
    formula = []
    for i, j in product(range(size), repeat=2):
        if i != j:
            formula.extend((-(i+1), a*(size+i+1), b*(size+j+1))
                           for a, b in product((-1, 1), repeat=2))
    for i in range(size):
        next_guard, last_guard = (i+1) % size+1, (i+2) % size+1
        sides = (next_guard, last_guard) if opposed and i == 0 else (-next_guard, -last_guard)
        formula.append((i+1, *sides))
    return formula


def antipodal_nominations(formula):
    """Use only exactly-one at requests and signed all-equal at every interior site group."""
    requests = selector_requests(formula)
    tables, occurrences = mandatory_requests(requests)
    return tables, requests, occurrences


def selector_requests(formula):
    if not formula or any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row for row in formula):
        raise ValueError("expected nonempty proper old ternary SAT")
    requests = []
    top = max(abs(v) for row in formula for v in row)
    for row in formula:
        selector = tuple(range(top+1, top+4))
        requests.append(selector)
        requests.extend((z, -lit, top+4+j) for j, (z, lit) in enumerate(zip(selector, row)))
        top += 6
    return requests


def mandatory_requests(requests):
    """Create one signed occurrence group per logical bit and a private port per literal."""
    circuit = Circuit()
    occurrences = defaultdict(list)
    for clause in requests:
        ports = [circuit.fresh() for _ in clause]
        circuit.put(ports, EXACT_ONE)
        for v, lit in zip(ports, clause):
            occurrences[abs(lit)].append(v if lit > 0 else -v)
    for places in occurrences.values():
        equal_ports(circuit, places)
    return circuit.tables, occurrences


def forced_port_clique(hidden, *, opposed=False):
    circuit = Circuit()
    by_site = [[] for _ in hidden]
    for i, j in combinations(range(len(hidden)), 2):
        left, right, dead = (circuit.fresh() for _ in range(3))
        circuit.put((left, right, dead), EXACT_ONE)
        reject_signal(circuit, dead)
        by_site[i].append(-left if hidden[i] else left)
        flip = hidden[j] ^ (opposed and (i, j) == (0, 1))
        by_site[j].append(right if flip else -right)
    first, d, e = (circuit.fresh() for _ in range(3))
    circuit.put((first, d, e), EXACT_ONE)
    reject_signal(circuit, d)
    reject_signal(circuit, e)
    by_site[0].append(first if hidden[0] else -first)
    for group in by_site:
        equal_ports(circuit, group)
    return circuit.tables, by_site
