"""Sufficient cut-gate values for a monotone remainder of a shared Boolean circuit."""

from itertools import combinations, product

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit


def cut_circuit(original, output, cut):
    """Replace named cut nodes by inputs and traverse only nodes needed by the output."""
    cut = tuple(cut)
    n = original.inputs
    if len(set(cut)) != len(cut) or any(not n <= v < n+len(original.gates) for v in cut):
        raise ValueError("invalid or repeated cut node")
    skeleton = Circuit(n+len(cut))
    wires = {i: i for i in range(n)}
    wires.update((node, n+j) for j,node in enumerate(cut))
    needed = set()
    stack = [output]
    while stack:
        node = stack.pop()
        if node not in wires and node not in needed:
            needed.add(node)
            stack.extend(original.gates[node-n][1])
    for node in sorted(needed):
        table, parents = original.gates[node-n]
        if not ((not parents and table in (0,1)) or (len(parents) == 2 and table in (8,14))):
            raise ValueError("exposed computation still has a nonmonotone or unsupported gate")
        wires[node] = skeleton.gate(table, (wires[v] for v in parents))
    return skeleton, wires[output]


def graph_families(n, k):
    """Minimal k-cliques and maximal (k-1)-partite graphs, each graph appearing once."""
    if not 3 <= k < n:
        raise ValueError("expected 3 <= k < n")
    edges = list(combinations(range(n), 2))
    positive = [sum(1 << i for i,(a,b) in enumerate(edges) if a in c and b in c)
                for c in combinations(range(n), k)]
    # Restricted growth words enumerate unordered nonempty color classes once.
    negative = []

    def distribute(prefix, colors):
        if len(prefix) == n:
            if colors == k-1:
                negative.append(sum(1 << i for i,(a,b) in enumerate(edges) if prefix[a] != prefix[b]))
            return
        for label in range(min(colors+1, k-1)):
            distribute((*prefix, label), max(colors, label+1))

    distribute((0,), 1)
    return positive, negative


def submasks(mask):
    current = mask
    while True:
        yield current
        if not current:
            return
        current = (current-1) & mask


def minimal_certificates(remainder, raw, actual, width, label):
    """Smallest-by-inclusion true (YES) or false (NO) cut subsets sufficient at this input."""
    all_bits = (1 << width)-1
    available = actual if label else all_bits ^ actual
    enough = []
    for subset in sorted(submasks(available), key=int.bit_count):
        if any(old & subset == old for old in enough):
            continue
        trial = subset if label else all_bits ^ subset
        if remainder(raw, trial) == label:
            enough.append(subset)
    return tuple(enough)


def minimum_uniform_conflicts(positive, negative, cap):
    """Exact uniform-pair minimum over true certificates of size <= cap and false certificates."""
    choices = [tuple(a for a in pool if a.bit_count() <= cap) for pool in positive]
    if not all(choices) or not all(negative):
        return None
    optimum = None
    for accepted in product(*choices):
        cost = sum(min(sum(bool(a & b) for a in accepted) for b in pool) for pool in negative)
        if optimum is None or cost < optimum:
            optimum = cost
    return optimum


def bundle_circuit(skeleton, output, raw_inputs, bundles):
    """Feed cut i by the OR of all dictionary markers whose bundle contains i."""
    width = skeleton.inputs-raw_inputs
    if any(mask < 0 or mask >= 1 << width for mask in bundles):
        raise ValueError("dictionary outside the cut")
    result = Circuit(raw_inputs+len(bundles))
    wires = list(range(raw_inputs))
    for i in range(width):
        sources = (raw_inputs+j for j, mask in enumerate(bundles) if mask >> i & 1)
        wires.append(result.fold(14, sources, 0))
    for table, parents in skeleton.gates:
        wires.append(result.gate(table, [wires[v] for v in parents]))
    return result, wires[output]
