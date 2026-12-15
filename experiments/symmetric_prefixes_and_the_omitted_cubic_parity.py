"""Keep both selection labels, both fees and the original 641 phase.

Conditional on the labels, use compressed coordinates for copies of the
same bit on the same side of the cut. Never trace an environment of a
transfer. The 496 splits are separate tests, not simultaneous protocols.
"""
from itertools import product
from math import sin, cos, log2
import numpy as np
from turning_the_tagged_exchange_with_one_common_boundary import field


def ent(p):
    p = p[p > 1e-14]
    assert abs(sum(p) - 1) < 1e-10
    return -float(p @ np.log2(p))


def vn(rho):
    return ent(np.linalg.eigvalsh(rho))


def pure(mat):
    return ent(np.linalg.svd(mat, compute_uv=False)**2)


def close(x, y):
    assert np.max(np.abs(np.array(x) - y)) < 1e-9, (x, y)


C = np.array([[1 - 2*((x & a).bit_count() % 2) for x in range(32)]
              for a in range(32)])
pairs = [(a, b) for a, b in product(range(1, 32), repeat=2) if C[a, b] == -1]
assert len(pairs) == 496
one = np.ones((32, 32))
small = {(a, b): 1 - np.outer(1-C[a], 1-C[b])/2 for a, b in pairs}


def original():
    cross = field()
    cols = 1 - 2*cross[::2]
    assert {tuple(v) for v in cols.T} == {tuple(v) for v in C}
    for (a, b), m in small.items():
        close([pure(z/32) for z in (m, C*m)], [1., 4.])
        # Copy a.X or b.Y to the opposite purifying register.
        for f, t in [(a, C), (b, C.T)]:
            for v in (1, -1):
                sl = C[f] == v
                close([pure(z[sl]/np.sqrt(512)) for z in
                       (one, t, m if f == a else m.T, (m if f == a else m.T)*t)],
                      [0., 4., 0., 4.])
    print("words", cross.size, "splits", len(pairs), "start 4 on all three")


def copied_subsets():
    for k in range(1, 6):
        labels = [w for w in range(32) if w.bit_count() == k]
        delta = []
        for (a, b), m in small.items():
            shifts = []
            for w in labels:
                # The receiver has the k-bit record. Each outcome supplies
                # one block of squared norm 2**(-k), differing by local phases.
                free = np.array([x for x in range(32) if not (x & w)])
                base = np.sqrt(len(free)*32)
                hs = [pure(t[free]/base) for t in (one, C, m, C*m)]
                difference = (hs[1]-hs[0]+hs[3]-hs[2])/2
                shifts.append(k + difference - 4)
                close(shifts[-1], ((a & w == a) + bool(b & w))/2)
            delta.append(np.mean(shifts))
        # Averaging over all ordered bases makes every split see this mean.
        close(np.mean(delta), (32 - 2**(5-k) + 2**k - 1)/62)
        print("sends", k, "min mean max", *(round(z, 10) for z in
              [min(delta), np.mean(delta), max(delta)]))


def signals(a, angle):
    return np.stack([np.full(32, cos(angle)), sin(angle)*C[a]], axis=1)


def parity_info(states, a):
    def avg(rows):
        return vn(rows.conj().T @ rows/len(rows))
    return avg(states) - sum(avg(states[C[a] == v]) for v in (1, -1))/2


def weak(theta, phi):
    u, v = signals(7, theta), signals(21, phi)
    if not theta:
        u = u[:, :1]
    if not phi:
        v = v[:, :1]
    qx, qy = vn(u.T@u/32)/2, vn(v.T@v/32)/2
    mat = np.einsum("xs,yt->xtys", u, v)/32

    def h(l):
        return pure((mat*l[:, None, :, None]).reshape(32*v.shape[1], -1))

    h0, hi = h(one), h(C)
    deltas = []
    shifts = []
    for (a, b), m in small.items():
        hm, hf = h(m), h(m*C)
        i_a, i_b = parity_info(u, a), parity_info(v, b)
        dm = 1 + h0 - hm
        assert -1e-9 <= dm <= i_a + i_b + 1e-9
        deltas.append(dm)
        shifts.append(2*(qx+qy) + (hi-h0+hf-hm)/2 - 4)
    assert np.mean(shifts) >= .2*(qx+qy)-1e-10
    return qx, qy, np.array(shifts), np.mean(deltas)


def reversing():
    for t in (.25, .01, .0001):
        before = 0
        # Deliver, send a response, then return each to its source.
        # The local original word is kept and independent of the other side.
        spent = 0
        record = []
        for i, (x, y) in enumerate([(t, 0), (t, t/3), (0, t/3), (0, 0)]):
            a, b, shifts, dm = weak(x, y)
            held = a+b
            spent += abs(held - (record[-1][0] if record else 0))
            now = shifts + 2*(spent-held)
            assert np.min(now-before) > -1e-9
            before = now
            record.append((held, spent, np.mean(now), dm))
        close(record[-1][2], 2*spent)
        print("weak", t, "retained, paid, shifted increase, mean rank-one loss")
        for row in record:
            print(*(round(z, 12) for z in row))


def phase_boundaries():
    # Both words retained. A general unitary diagonal in the two words
    # can change their coherent Holevo terms without revealing classical X.
    rng = np.random.default_rng(1721)
    for z in (one, C, np.exp(.41j*C), np.exp(1j*rng.normal(size=C.shape))):
        z = z/32
        k = pure(z)
        hi = pure(z*C)
        dm, df, pay_a, pay_b = [], [], [], []
        for (a, b), m in small.items():
            hm, hf = pure(z*m), pure(z*m*C)
            dm.append(1+k-hm)
            df.append(4+k-hf)
            infos = []
            for w, f, j in ((z, a, m), (z.T, b, m.T)):
                # Conditioning on the extra parity puts both orientations
                # into the same local orbit. Check that directly.
                s = []
                for sig in (1, -1):
                    sl = C[f] == sig
                    s.append(pure(np.sqrt(2)*w[sl]))
                    close(s[-1], pure(np.sqrt(2)*(w*j)[sl]))
                info = k - np.mean(s)
                infos.append(info)
                (pay_a if len(infos) == 1 else pay_b).append(info)
            assert dm[-1] <= sum(infos) + 1e-9
        assert np.mean(pay_a) <= k/5+1e-9 and np.mean(pay_b) <= k/5+1e-9
        assert np.mean(df) <= 8*k/5+1e-9
        w = (5+k-hi+np.mean(df)-np.mean(dm))/2
        assert 2*w <= 3.6*k-np.mean(dm)+1e-9
        print("both sides", *(round(t, 10) for t in
              (k, np.mean(dm), np.mean(df), np.mean(pay_a), np.mean(pay_b), w)))


def cq_test():
    rng = np.random.default_rng(641)
    largest = 0
    for j in range(60):
        z = rng.normal(size=(32, 5, 2)) + 1j*rng.normal(size=(32, 5, 2))
        st = z @ z.conj().transpose(0, 2, 1)
        st /= np.trace(st, axis1=1, axis2=2)[:, None, None]
        if j % 2:
            st[1:] = st[1]
        h = vn(st.mean(axis=0))
        full = h - np.mean([vn(r) for r in st])
        cost = sum(h - sum(vn(st[row == v].mean(axis=0)) for v in (1, -1))/2
                   for row in C[1:])
        assert cost > 0 and full <= 2*cost
        largest = max(largest, full/cost)
    print("noncommuting ensembles 60 max ratio", round(largest, 9))

    # Initially X is uniform. The conditioning flag has probability 1/2.
    # Its exceptional posterior has mass p on zero and is flat elsewhere.
    # Send the indicator of zero only in that branch.
    for k in [6, 12, 32, 64]:
        p = 2.**(-k)
        hb = -p*log2(p)-(1-p)*np.log1p(-p)/np.log(2)
        # I(M:a.X) = p D(delta_0||p0) + (1-p)D(Ber(15/31)||Ber(p0)).
        # Evaluate second term in high precision to avoid cancellation.
        from decimal import Decimal, localcontext
        with localcontext() as c:
            c.prec = 65
            s, t = Decimal(15)/31, Decimal(p)
            r = t+(1-t)*s
            ip = (-t*r.ln() + (1-t)*(s*(s/r).ln() +
                  (1-s)*((1-s)/(1-r)).ln()))/Decimal(2).ln()
        print("conditional ratio", k, round(hb/(31*float(ip)), 8))


def bypass():
    # Both tags, both payloads. The active branch implements (Z⊗Z)F
    # times the local pad by moving both payloads. Both flags are retained.
    F = np.eye(16).reshape(4, 4, 4, 4).transpose(1, 0, 2, 3).reshape(16, 16)
    g = np.kron(np.diag([1, -1, -1, 1]), F)
    for s, u in product([1, -1], repeat=2):
        rho = (np.eye(64)+s*u*g)/64
        close(u*g@rho, s*rho)
        close(vn(rho), 5)
        # At the first crossing and at the second, the two sites
        # separately miss at least one tag. Their payload marginals are flat.
        # After Alice sends her payload, the sign is a product across
        # the split of her tag from Bob's tag and the two payloads.
        close(np.kron(u*np.diag([1, -1]), np.kron(np.diag([1, -1]), F))@rho, s*rho)
        for j in [0, 1]:
            block = rho.reshape(2, 2, 16, 2, 2, 16)
            rem = np.trace(block, axis1=j, axis2=j+3).reshape(32, 32)
            close(rem, np.eye(32)/32)
    for p in [.01, .25, .5]:
        q = 4*p
        close(4*(1-p) + 2*(2*p), 4.)  # in flight, active phase local
        # Direct phase entropies on orthogonal same-flag blocks.
        gains = []
        for m in small.values():
            before = ((1-p)*pure(m/32) + p*pure(m*C/32) + 5*p)/2
            after = (p*pure(m/32) + (1-p)*pure(m*C/32) + 5*(1-p))/2
            gains.append(2*q + after - before)
        close(gains, 4)
        print("restored", p, "half fee", q, "shifted", round(np.mean(gains), 8))


if __name__ == "__main__":
    original()
    copied_subsets()
    reversing()
    phase_boundaries()
    cq_test()
    bypass()
