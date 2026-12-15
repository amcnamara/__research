"""Recover the two minimal forbidden lists inside a signed matching.

Every subset of the zero demands is decided. The normalizing change
of coordinates is computed from the recovered wires, without a chart hint.
"""

from itertools import product

from checking_the_last_colour_of_a_ternary_matching import expected, model, sample
from retaining_a_matching_of_requested_ternary_colours import read as acquire
from retaining_a_matching_of_requested_ternary_colours import solve
from testing_two_prescribed_readings_on_the_original_dense_clauses import joint_check


def full(U, k, d, g, h, S, fixed, log, cap=1):
    n = len(U)
    m = (k + 1) // 2
    if not k % 2 or m < 3 or not m % 2 or (n - 4) % (4 * m):
        return
    r = (n - 4) // (4 * m)
    if r < 26 or r % 2:
        return
    T = r * m + 1
    L = 2 * T
    _, _, _, q, offset = model(m, r)
    site = {a: i for i, (a, b) in enumerate(U)}
    if {g, h} - site.keys():
        return
    for first, direction in product((g, h), (1, -1)):
        # A shore swap reverses every wire. All matching offsets are zero.
        def tail(e, direction=direction):
            return (e // 2 + (k if direction < 0 else 0)) % n

        start = (site[first] - direction * tail(q[5])) % n
        labels = [
            U[
                (start + direction * (j // 2 + (k + 1 - j % 2 if direction < 0 else 0)))
                % n
            ][1 - j % 2]
            for j in range(2 * n)
        ]
        if {labels[q[5]], labels[q[6]]} != {g, h}:
            continue
        if fixed.keys() - {labels[j] for j in q}:
            continue
        for sign in (1, -1):
            # beta[head]-beta[tail] = desired offset - direction*sign*given offset
            beta = {0: 0}
            todo = [0]
            for i in todo:
                for j, t in ((2 * i, k + 1), (2 * i + 1, k)):
                    dest = (i + t) % n
                    if dest not in beta:
                        beta[dest] = (
                            beta[i] + offset[j] - direction * sign * d[labels[j]]
                        ) % 3
                        todo.append(dest)
            if any(
                (
                    beta[(j // 2 + k + 1 - j % 2) % n]
                    - beta[j // 2]
                    - offset[j]
                    + direction * sign * d[e]
                )
                % 3
                for j, e in enumerate(labels)
            ):
                continue
            shift = 2 * (sign * S - beta[tail(q[5])] - beta[tail(q[6])]) % 3
            names = {labels[e]: j for j, e in enumerate(q)}
            placed = {
                names[e]: (sign * x + beta[(direction * (site[e] - start)) % n] + shift)
                % 3
                for e, x in fixed.items()
            }
            if any(placed.values()) or {5, 6} & placed.keys():
                continue
            target = [0] * L
            missing = next(
                (j for j in range(L) if j not in placed and expected(j, T, r)), None
            )
            log.append((n, k, len(placed), missing))
            if missing is not None:
                target[missing] = expected(missing, T, r)[0]
            elif {T - 1, T} & placed.keys():
                return False
            else:
                target[T - 1], target[T] = 1, 2
            pins = {
                labels[e]: (sign * (target[j] - shift - beta[tail(e)])) % 3
                for j, e in enumerate(q)
                if j not in (5, 6)
            }
            assert all(pins[e] == x for e, x in fixed.items())
            W = solve(U, k, d, g, h, S, pins, log, 0)
            assert W
            return W


def read(C, J, log=None):
    return acquire(C, J, log, backend=full)


def direct():
    # Only the two horizontal fluxes and the two incident
    # top departures occur in the shorter check.
    from retaining_a_matching_of_requested_ternary_colours import pairs, step

    o = (1, 2, 0)
    for x, y in product(range(3), repeat=2):
        w = set(pairs)
        for op, t in ((o, x), ((0, 0, 2), y), ((0, 0, 1), 0)):
            w = {r for z in w for r, b in step(*op, 0, t)[z]}
        if not x * y:
            assert all(sum(z) % 3 for z in w)
    w = set(pairs)
    for op in (o, (0, 0, 0), (0, 0, 0)):
        w = {r for z in w for r, b in step(*op, 0, 0)[z]}
    assert w and all(sum(z) % 3 == 0 for z in w)
    print("three columns at each end")
    # Work directly on the two half arcs in the base case, with real
    # reversed departures both zero in the canonical chart.
    n, k, U, q, d = model(3, 26)
    T = n // 4
    s = T + 28

    def path(start, stop, r, pins):
        H = {r}
        for t in range(start, stop):
            j = t % (2 * T)
            i = (q[j] // 2 - k) % n
            M = step(
                d[U[i - k - 1][1]],
                d[U[i - 1][1]],
                d[U[i][0]],
                pins.get((j - s) % (2 * T), 0),
                pins.get(j, 0),
            )
            H = {b for a in H for b, _ in M[a]}
        return H

    assert (0, 0) in path(16, 16 + s, (2, 0), {10: 1})
    assert (2, 0) in path(16 + s, 16 + 2 * T, (0, 0), {10: 1})
    assert any(z in path(0, 2 * T, z, {T - 1: 1, T: 2}) for z in pairs)
    print("two free pins and two independent repeat locations")


if __name__ == "__main__":
    direct()
    for m, r in ((3, 26), (5, 28)):
        T = r * m + 1
        I = {j for j in range(2 * T) if expected(j, T, r)}
        for seed in (37, 38):
            C, J = sample(m, seed, r)
            for A, ok in (
                (I, True),
                (I | {T - 1}, False),
                (I | {T}, False),
                ((I | {T - 1, T}) - {10}, True),
            ):
                H = [J[j][0] for j in sorted(A)]
                W = read(C, H, L := [])
                print(len(C), seed, len(A), bool(W), L, flush=True)
                if ok:
                    joint_check(C, H, W)
                else:
                    assert W is False
