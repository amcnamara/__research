"""Independent checks for the two partial totals before cubic filtering.

Run with Python 3 and NumPy. Bits on the tape run left to right. A random
isometry emits a tape bit and a work bit, keeping one qubit in transit.
The direct contraction retains all work labels. The cut tests trace them
out from opposite directions without consulting the direct amplitudes.
"""

from collections import Counter, defaultdict
from math import log2, sqrt

import numpy as np

TOL = 2e-11


def cubic(b):
    poly = {3: 11, 5: 37, 7: 131}[b]

    def mul(x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            y >>= 1
            x = (x << 1) ^ (poly if x >> (b - 1) else 0)
        return r

    return [x << b | mul(x, mul(x, x)) for x in range(1 << b)]


def entropy(masses):
    total = sum(masses)
    return sum(p / total * log2(total / p) for p in masses if p)


def coherent(m, seed):
    rng = np.random.default_rng(seed)
    gates = []
    direct = np.array([[[1.0, 0.0]]], complex)
    for _ in range(m):
        q = np.linalg.qr(rng.normal(size=(8, 2)) + 1j * rng.normal(size=(8, 2)))[0]
        k = q.reshape(2, 2, 2, 2)
        gates.append(k)
        n = direct.shape[0] * 2
        direct = np.einsum("aei,bcoi->abeco", direct, k).reshape(n, n, 2)
    masses = (abs(direct) ** 2).sum(axis=1)
    assert abs(masses.sum() - 1) < TOL
    return gates, masses


def adjoint(m):
    return m.conj().swapaxes(-1, -2)


def two_sides(gates, j):
    left = np.array([[[1, 0], [0, 0]]], complex)
    for k in gates[:j]:
        left = np.array([sum(v @ rho @ adjoint(v) for v in line) for rho in left for line in k])
    right = np.eye(2, dtype=complex)[None, :, :]
    for k in gates[: j - 1 : -1]:
        right = np.array(
            [sum(adjoint(v) @ effect @ v for v in line) for line in k for effect in right]
        )
    return left, right


def flags(m, word):
    def bit(i):
        return 1 << (m - 1 - i)

    x = 0
    for i in reversed(range(m)):
        allow = not any(x & bit(k) for r, k in links(m) if r == i)
        if allow:
            x |= word & bit(i)
    return x


def links(m):
    return [(0, m - 1), (2, 4), (6, 7)]


def evaluate_cut(A, B, U, V, graph, eps):
    # A is a POVM, B an ensemble of total trace one.
    r = len(A[0])
    assert np.max(abs(A.sum(axis=0) - np.eye(r))) < TOL
    q = np.einsum("aij,bji->ab", A, B).real
    assert abs(q.sum() - 1) < TOL and q.min() > -TOL
    rho = eps / 2
    sigma = eps**2 / (8 * r)
    heavyA = np.trace(A, axis1=1, axis2=2).real > rho
    heavyB = q.sum(axis=0) > sigma
    assert heavyA.sum() <= r / rho and heavyB.sum() <= 1 / sigma
    mask = np.isin(np.bitwise_xor.outer(U, V), graph) & ~heavyA[:, None] & ~heavyB[None, :]
    overlaps = np.einsum("aij,bji->ab", A, A).real
    np.fill_diagonal(overlaps, 0)
    charges = []
    for j in range(len(V)):
        D = mask[:, j]
        w = overlaps[D][:, D].sum()
        assert np.linalg.eigvalsh(A[D].sum(axis=0))[-1] <= rho + sqrt(max(0, w)) + TOL
        charges.append(w)
    pay = np.dot(q.sum(axis=0), charges)
    assert pay <= 2 * r * sigma + TOL
    assert q[mask].sum() <= eps + TOL
    return q, mask, pay


def trial(gates, raw, graph, variant, eps=0.88):
    m = len(gates)
    all_flags = np.array([flags(m, w) for w in range(1 << m)])
    full = raw.sum(axis=1)
    retained = raw[:, 1] * np.isin(all_flags, graph)
    p = retained.sum()
    assert p > 0
    delta = total_miss = largest = 0
    cases = offdiag = 0
    for j in range(1, m):
        a, b = two_sides(gates, j)
        trace = np.einsum("aij,bji->ab", a, b).real
        assert np.max(abs(trace.ravel() - full)) < TOL
        X = all_flags.reshape(trace.shape)
        right = X[0] % (1 << (m - j))
        labels = [
            tuple(int((z >> (m - 1 - k)) & 1) for i, k in links(m) if i < j <= k) for z in right
        ]
        C = a.sum(axis=0)
        val, R = np.linalg.eigh(C)
        assert min(val) > 0
        root = (R * np.sqrt(val)) @ adjoint(R)
        inv = np.linalg.inv(root)
        deficit = miss = 0
        for serial, t in enumerate(sorted(set(labels))):
            idx = np.array([i for i, x in enumerate(labels) if x == t])
            low = (1 << (m - j)) - 1
            x = X[:, idx]
            prefix = x[:, 0] & ~low
            suffix = right[idx]
            assert np.array_equal(np.bitwise_xor.outer(prefix, suffix), x)
            U, u = np.unique(prefix, return_inverse=True)
            V, v = np.unique(suffix, return_inverse=True)
            mat = np.zeros((len(U), len(V)))
            np.add.at(mat, (u[:, None], v[None, :]), trace[:, idx])
            weight = mat.sum()
            true = mat / weight
            A = np.array([inv @ a[u == s].sum(axis=0) @ inv for s in range(len(U))])
            B = np.array([root @ b[idx[v == s]].sum(axis=0) @ root / weight for s in range(len(V))])
            if variant == "perturbed":
                # Vary the proxy separately by cut and suffix syndrome.
                if (serial + j) % 3 == 0:
                    A = true.sum(axis=1)[:, None, None]
                    B = true.sum(axis=0)[:, None, None]
                else:
                    phase = np.diag([1, np.exp(0.31j * (1 + serial + j))])
                    B = phase @ B @ adjoint(phase)
            q, missed, pay = evaluate_cut(A, B, U, V, graph, eps)
            if variant == "unmodified":
                assert np.max(abs(true - q)) < TOL
            f = np.sqrt(true * np.maximum(q, 0)).sum()
            d = max(0, 1 - f * f)
            assert abs(((np.sqrt(true) - f * np.sqrt(np.maximum(q, 0))) ** 2).sum() - d) < TOL
            deficit += weight * d
            miss += weight * true[missed].sum()
            largest = max(largest, d)
            offdiag += pay > TOL
            cases += 1
            # Check the unsummed event bound on the original herald, too.
            kept = retained.reshape(trace.shape)[:, idx][missed[u[:, None], v[None, :]]].sum()
            assert kept <= weight * true[missed].sum() + TOL
        assert miss <= (sqrt(eps) + sqrt(deficit)) ** 2 + TOL
        delta += deficit
        total_miss += miss
    assert total_miss <= (sqrt((m - 1) * eps) + sqrt(delta)) ** 2 + TOL

    assert offdiag and total_miss > 0
    return cases, offdiag, total_miss, p, delta, largest


def crossing_instrument():
    # Product truncation of a pure two-qubit resource. Conditional on a
    # left weak measurement, either retain a local qubit or send it to
    # the other side. At both ends a local isometry writes a visible bit,
    # keeping an inaccessible work space. The proxy can lose a whole branch.
    rng = np.random.default_rng(209940)

    def iso(n, d):
        return np.linalg.qr(rng.normal(size=(n, d)) + 1j * rng.normal(size=(n, d)))[0]

    worst = 0.0
    lost = 0
    for h in range(80):
        tiny = 2.0 ** (-1 - h % 12)
        orig = np.diag(np.sqrt([1 - tiny, tiny]))
        proxy = orig.copy()
        proxy[1, 1] = 0
        rates = rng.random(2) if h % 4 else np.array([0.0, 1.0])
        left = iso(8, 2)
        D = cost = source = proxy_mass = 0.0
        for send, p in enumerate([rates, 1 - rates]):
            L = iso(8, 8 if not send else 4)
            R = iso(8, 2 if not send else 4)

            def branch(state, send=send, L=L, R=R, p=p, left=left):
                wire = left @ np.diag(np.sqrt(p)) @ state
                out = L @ wire.reshape(8 >> send, -1) @ R.T
                return out, (abs(out.reshape(2, 4, 2, 4)) ** 2).sum(axis=(1, 3))

            x, P = branch(orig)
            y, Q = branch(proxy)
            assert np.linalg.matrix_rank(y, tol=TOL) <= 1 << send
            source += P.sum()
            proxy_mass += Q.sum()
            assert P.sum() > 0
            if Q.sum() < TOL:
                lost += 1
                D += P.sum()
            else:
                D += max(0, P.sum() - np.sqrt(P * Q).sum() ** 2 / Q.sum())
            cost += ((np.sqrt(P) - np.sqrt(Q)) ** 2).sum()
            assert np.linalg.norm(np.sqrt(P) - np.sqrt(Q)) <= np.linalg.norm(x - y) + TOL
        assert abs(source - 1) < TOL and abs(proxy_mass - (1 - tiny)) < TOL
        assert D <= cost + TOL and cost <= tiny + TOL
        worst = max(worst, D / tiny)
    assert lost == 20 and abs(worst - 1) < TOL
    return lost, worst


def crossings():
    # One *linear permission matrix*, no external transcript. Tape order:
    # b unused decisions with permissions given by the final b bits, then
    # b freely recorded cube bits, then b free input bits. No active decoder
    # contribution from the dummy positions. Suffix syndromes carry genuine
    # crossing information even though the dummy control bits are zero.
    b = 7
    n = 1 << b
    graph = cubic(b)
    flags = [(y % n) << b | (y >> b) for y in graph]
    g = [1 << (b - 1 - i) for i in range(b)] + [0] * (2 * b)
    eps = 0.75
    # True conditional law factors by fixing one of its margins, at all cuts.
    prefix, suffix = defaultdict(set), defaultdict(set)
    signals = {}
    for j in range(3 * b + 1):
        groups = defaultdict(list)
        for z in flags:
            right = z % (1 << (3 * b - j))
            t = tuple((r & right).bit_count() % 2 for r in g[:j])
            signals[z, j] = t
            groups[t].append((z, right))
        for t, group in groups.items():
            a = Counter(z ^ right for z, right in group)
            w = Counter(right for z, right in group)
            assert min(len(a), len(w)) == 1
            for z, right in group:
                if a[z ^ right] > len(group) * eps / 2:
                    prefix[z].add(j)
                if w[right] > len(group) * eps**2 / 8:
                    suffix[z].add(j)
    pairs = Counter()
    for z in flags:
        j = min(k for k in suffix[z] if k > 0)
        i = max(k for k in prefix[z] if k < j)
        pairs[i, j, signals[z, i], signals[z, j]] += 1
    assert len({ij[:2] for ij in pairs}) == 1
    assert entropy(pairs.values()) == b - 3
    assert all(j == i + 1 for i, j, _, _ in pairs)
    return next(iter(pairs))[:2], entropy(pairs.values()), b


def collisions():
    rng = np.random.default_rng(93358)
    stats = Counter()
    for b in (3, 5, 7):
        G = cubic(b)
        for _ in range(180):
            # One random invertible coordinate change by wire additions.
            cols = [1 << i for i in range(2 * b)]
            for _ in range(6 * b):
                i, k = rng.choice(2 * b, 2, replace=False)
                cols[i] ^= cols[k]

            def image(z, cols=cols):
                value = 0
                for r, c in enumerate(cols):
                    if (z >> r) & 1:
                        value ^= c
                return value

            i, j = sorted(rng.choice(2 * b + 1, 2, replace=False))
            assigned = {}
            for z in G:
                y = image(z)
                # Duplicate representations can use dependent columns. Keep
                # the first chosen one so every label is counted only once.
                for _ in range(3):
                    swap = int(rng.integers(4))
                    left = (y % (1 << i)) ^ swap
                    right = ((y >> j) << j) ^ swap
                    assigned.setdefault(z, (left, right, y ^ left ^ right))
            a = len({x[0] for x in assigned.values()})
            d = Counter(x[1] for x in assigned.values())
            c = sum(v * (v - 1) for v in d.values())
            assert c <= 2 * a * a * (1 << (j - i))
            assert len(G) ** 2 <= len(d) * (len(G) + c)
            stats["ordered"] += c
            stats["unequal"] += a != len(d)
            stats["tests"] += 1
    return dict(stats)


def rare():
    for b in [3, 5, 7]:
        n = 1 << b
        G = cubic(b)
        assert len({z % n for z in G}) == n
        p = 1 / b**2
        law = np.zeros(n * n)
        law[G] = p / n
        law[1] += 1 - p
        observed = law[G].sum()
        assert abs(observed - p) < TOL
        # Independent normalization at every tested cut.
        for j in range(1, 2 * b):
            prox = np.zeros_like(law)
            prox[1] = 1
            f = np.sqrt(law * prox).sum()
            assert abs(1 - f * f - p) < TOL
            assert np.linalg.matrix_rank(prox.reshape(1 << j, -1)) == 1
        pure = np.sqrt(law)
        ent = 0
        for j in range(1, 2 * b):
            lam = np.linalg.svd(pure.reshape(1 << j, -1), compute_uv=False) ** 2
            assert sum(lam[1:]) <= p + TOL
            assert sum(t * log2(k + 1) for k, t in enumerate(lam)) <= entropy(lam) + TOL
            tail = sum(lam[1 << r :].sum() for r in range(1, b + 1))
            assert tail <= entropy(lam) + TOL
            ent += entropy(lam)
        mid = np.zeros_like(law)
        mid[G] = 1 / n
        assert np.linalg.matrix_rank(mid.reshape(n, n)) == n
        print(f"b={b} uniform hit 1/{n}, rare hit {p:.9f}, summed entanglement {ent:.9f}")


if __name__ == "__main__":
    gates, raw = coherent(10, 51821)
    # A fixed interleaved affine decoder, written here in tape coordinates.
    columns = [1, 5, 3, 8, 7, 0, 9, 4, 6, 2]
    valid = [sum(((z >> k) & 1) << i for i, k in enumerate(columns)) for z in cubic(5)]
    for mode in ["unmodified", "perturbed"]:
        rows, off, mass, p, d, peak = trial(gates, raw, valid, mode)
        print(
            f"{mode} slices {rows}, positive overlaps {off}, sum missed {mass:.9f}, "
            f"herald {p:.9f}, deficit {d:.9f}, maximum conditional deficit {peak:.9f}"
        )
    print("absent branches, maximum relative deficit", crossing_instrument())
    print("guard records, joint bits, label bits", crossings(), "collisions", collisions())
    rare()
