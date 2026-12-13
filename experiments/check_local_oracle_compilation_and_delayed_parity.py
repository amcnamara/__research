"""Check written gate substitution, fractional assignment and coherent random parity lookups."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import asin, ceil, pi, sin, sqrt
from random import Random

import numpy as np

from prefix_parities_from_overlapping_terms_and_decomposable_circuits import ArithmeticSelector
from two_name_prism_files_for_oracle_compilation import written_gate_cnf
from two_unmeasured_sat_names_in_a_parsimonious_prism import compile_guarded_prism


def written():
    rng = Random(512)
    extensions = cases = 0
    for width in range(1, 5):
        for _ in range(20):
            circuit = ArithmeticSelector(width)
            for _ in range(rng.randrange(1, 6)):
                circuit.join(rng.choice(("and", "xor")), rng.randrange(len(circuit.nodes)),
                             rng.randrange(len(circuit.nodes)))
            variables, rows = written_gate_cnf(circuit)
            witnesses = Counter()
            for full in range(1 << variables):
                if all(any(((full >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in row) for row in rows):
                    witnesses[full % (1 << width)] += 1
                extensions += 1
            assert all(witnesses[x] == circuit.evaluate(x) for x in range(1 << width))
            host = compile_guarded_prism(variables, rows, 2)
            assert len(host.checks) < 100*(variables+len(rows))
            cases += 1
    # The unexpanded oracle symbol has no local Boolean predecessors.
    circuit.nodes.append(("opaque", 0, 0))
    try:
        written_gate_cnf(circuit)
    except ValueError:
        pass
    else:
        raise AssertionError("an opaque gate was silently substituted")
    print("Written circuit descriptions and complete extension tests", cases, extensions)


def pack_replications(size, width, packing):
    """Use a supplied optimal basic fractional packing to assign one opponent to each mark."""
    assert len(packing) <= width
    nu = sum(w for _, w in packing)
    capacity = ceil((size+width)/nu)
    slots = []
    for edge, weight in packing:
        slots.extend([edge]*int(capacity*weight))
    assert len(slots) >= size
    groups = [[i for i, edge in enumerate(slots[:size]) if (edge >> j) & 1] for j in range(width)]
    assert max(map(len, groups)) <= capacity
    return slots[:size], groups


def block_search(size):
    """Exact one-mark search schedule in the ideal-query model, with one final checking call."""
    k = max(0, ceil(pi/(4*asin(1/sqrt(size)))-0.5))
    amplitude = sin(pi/(4*k+2))
    initial = np.full(size+1, amplitude)
    initial[size] = sqrt(max(0, 1-size*amplitude**2))
    assert abs(initial @ initial-1) < 1e-12
    for mark in [None, 0, size-1]:
        state = initial.copy()
        for _ in range(k):
            if mark is not None:
                state[mark] *= -1
            state = 2*(initial @ state)*initial-state
        if mark is None:
            assert np.linalg.norm(state-initial) < 1e-10
        else:
            assert abs(state[mark]**2-1) < 1e-10
    return k+1


def packing():
    trials = labels = 0
    for width in range(1, 14):
        for changed in range(1, width+1, 2):
            # All allowed changed sets have odd weight. The zero string is the only zero file.
            # Cyclic intervals give an optimal packing even if every set of this size is allowed.
            edges = [sum(1 << ((j+i) % width) for j in range(changed)) for i in range(width)]
            primal = [(e, Fraction(1, changed)) for e in edges]
            dual = [Fraction(1, changed)]*width
            assert sum(dual) == sum(x for _, x in primal) == Fraction(width, changed)
            for j in range(width):
                assert sum(x for e, x in primal if e >> j & 1) == 1
            assert all(sum(dual[j] for j in support) >= 1
                       for support in combinations(range(width), changed))
            for size in (width, 2*width+1, 251):
                choices, groups = pack_replications(size, width, primal)
                for mark in range(size):
                    emitted = sum(1 << j for j, block in enumerate(groups) if mark in block)
                    assert emitted == choices[mark] and emitted.bit_count() == changed
                    labels += 1
                trials += 1
    print("Fractional replications, correct one-mark files", trials, labels)


def hit_limit():
    # A measured random first stage samples a different set of queries at each label.
    # Check exact simultaneous cost, including a branch which has already seen a mark.
    checks = 0
    for size, width in product(range(2, 19), range(1, 9)):
        for pre in range(size+1):
            q = ceil((size-pre)/width)
            labels = []
            for pivot in range(size):
                order = [(pivot+j) % size for j in range(size)]
                labels.append((set(order[:pre]), [set(order[pre+j::width]) for j in range(width)]))
            for i in range(size):
                hits = sum(i in seen for seen, groups in labels)
                changes = [sum(i in group[j] for _, group in labels) for j in range(width)]
                assert hits == pre and sum(changes) == size-pre
                assert max(changes) <= q and pre+width*q >= size
                checks += 1
    print("Classical transcript and charged local changes", checks)


def walsh_rows(matrix):
    width = len(matrix)
    step = 1
    while step < width:
        for start in range(0, width, 2*step):
            left = matrix[start:start+step].copy()
            right = matrix[start+step:start+2*step].copy()
            matrix[start:start+step] = left+right
            matrix[start+step:start+2*step] = left-right
        step *= 2


def coupled_test(width, target, rng):
    """Integer purification, omitting common powers of sqrt(2) from both sides."""
    alphabet = 1 << width
    all_bits = alphabet-1
    span = 1 << width.bit_length()
    # A response-register Fourier bit controls the query. Padding addresses are inert.
    workspace = 2*span
    reference = np.zeros((workspace, alphabet), dtype=np.int64)
    reference[0, 0] = 1
    reference[0, all_bits] = (-1)**target
    delayed = np.zeros_like(reference)
    delayed[0, 0] = 1
    threshold = (width+1)//2
    for call in range(1, threshold+4):
        if call == threshold:
            assert all(not delayed[:, mask].any() for mask in range(alphabet)
                       if 2*mask.bit_count() >= width)
            delayed += ((-1)**target)*delayed[:, ::-1].copy()
        # A common noncommuting family of coherent mixers between requested addresses.
        permutation = rng.permutation(workspace)
        signs = rng.choice(np.array([-1, 1], dtype=np.int64), size=(workspace, 1))
        for state in (reference, delayed):
            state[:] = signs*state[permutation]
            walsh_rows(state)
            for j in range(width):
                state[span+j] = state[span+j, np.arange(alphabet) ^ (1 << j)]
        if call < threshold:
            assert np.array_equal(reference @ reference.T, 2*(delayed @ delayed.T))
        else:
            assert np.array_equal(delayed, reference)
    return threshold+3


def online():
    histories = gram_checks = calls = 0
    rng = np.random.default_rng(5107)
    for width in range(1, 11):
        first = (width+1)//2
        full = (1 << width)-1
        early = [s for s in range(1 << width) if s.bit_count() < first]
        for target in (0, 1):
            accepted = [x for x in range(1 << width) if x.bit_count() % 2 == target]
            kernel = np.zeros(1 << width, dtype=np.int64)
            kernel[accepted] = 1
            walsh_rows(kernel)
            assert kernel[0] == len(accepted) and kernel[full] == (-1)**target*len(accepted)
            assert not kernel[1:full].any()
            for s in early:
                assert all(kernel[s ^ t] == len(accepted)*int(s == t) for t in early)
                gram_checks += len(early)
            a = (1 << first)-1
            assert max(a.bit_count(), (a ^ full).bit_count()) == first
            assert kernel[a ^ (a ^ full)] == (-1)**target*len(accepted)
            calls += coupled_test(width, target, rng)
            histories += len(early)
        assert all(2*s.bit_count() < width for s in early)
    print("Masks before commitment, early Gram entries, actual interleaved coherent calls",
          histories, gram_checks, calls)
    for n, width in [(16, 2), (1024, 21), (4096, 64), (16384, 512)]:
        first = (width+1)//2
        search = block_search(n)
        load = ceil(search/first)
        assert first*load >= search
        print("Source cells, target fields, commitment call, source queries, per-call cap",
              n, width, first, search, load)


if __name__ == "__main__":
    written()
    packing()
    hit_limit()
    online()
