"""Check joint marginal invariance and cut tails after entangling nonlocal controls."""
from collections import defaultdict
from math import sqrt


def hadamard(state, i):
    output = state.copy()
    for z in range(len(state)):
        if not (z >> i) & 1:
            y = z ^ (1 << i)
            output[z] = (state[z] + state[y]) / sqrt(2)
            output[y] = (state[z] - state[y]) / sqrt(2)
    return output


def cnot(state, i, j):
    return [state[z ^ (((z >> i) & 1) << j)] for z in range(len(state))]


def law(state, edges):
    out = defaultdict(float)
    for z, amp in enumerate(state):
        bits = tuple(((z >> i) ^ (z >> j)) & 1 for i,j in edges)
        out[bits] += abs(amp)**2
    return out


def check():
    n = 10
    edges = [(i, (i+1) % n) for i in range(n)]
    initial = [0.0] * (1 << n)
    initial[0] = 1
    # Prepare two different product inputs, then build independent local entangled pairs.
    checked = tails = selections = 0
    for init_step in [1, 3]:
        source = initial
        for i in range(0, n, init_step):
            source = hadamard(source, i)
        for i in range(0, n, 2):
            source = cnot(source, i, i+1)
        for p, q in [(0, 4), (2, 7), (1, 5)]:
            branch = cnot(hadamard(source, p), p, q)
            # The event selects one outcome at an exceptional endpoint. Its sublaw
            # is dominated on unaffected data by dropping the outcome requirement.
            for outcome in (0, 1):
                selected = [a if (z >> q) & 1 == outcome else 0.0 for z, a in enumerate(branch)]
                traced = [source, branch, selected]
                marked = {p, q}
                for i in range(1, n, 2):
                    j = (i+1) % n
                    traced = [cnot(hadamard(state, i), i, j) for state in traced]
                    if marked.intersection((i, j)):
                        marked.update((i, j))
                good = [e for e in edges if not marked.intersection(e)]
                bad_count = len(edges)-len(good)
                assert good
                ref, alt, post = [law(state, good) for state in traced]
                for v in ref.keys() | alt.keys() | post.keys():
                    assert abs(ref[v]-alt[v]) < 1e-10 and post[v] <= ref[v]+1e-10
                    checked += 1
                full_ref, full_alt, full_post = [law(state, edges) for state in traced]
                for t in range(n+1):
                    cap = sum(a for v,a in full_ref.items() if sum(v) >= t-bad_count)
                    change = sum(a for v,a in full_alt.items() if sum(v) >= t)
                    conditional_mass = sum(a for v,a in full_post.items() if sum(v) >= t)
                    assert max(change, conditional_mass) <= cap + 1e-10
                    tails += 1
                selections += 1
    return checked, tails, selections


if __name__ == '__main__':
    print('Joint outside marginals, cut-tail comparisons, heralded schedules:', *check())
