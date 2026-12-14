"""A full fresh second load after a long signed retained SAT walk.

The raw partner and direction labels are different instruments when the
site register is reused. Sum their complete subnormalized outputs.
"""

from math import comb, pi, sqrt
import numpy as np

from fresh_walk_work_and_classical_native_sat_passage import HOT, COLD, RATE, sectors

HOT, COLD = float(HOT), float(COLD)
SITE = np.arange(4)
PAY = np.array(RATE, dtype=float)


def problem(h, damage, weight):
    # The h common bits change both parity coordinates. At h=1 with
    # damage=None this is the two-check signed path, after a gauge.
    e = np.array([0, 1, 1, 2] if damage is None else
                 [damage, damage+1, 63-damage, 64-damage])
    mass = weight**e
    p = np.zeros((4, 4))
    for d in (1, 2, 3):
        other = mass[SITE^d]
        p[SITE, SITE^d] = (h if d == 3 else 1)*other/(2*(h+2)*(mass+other))
    p[SITE, SITE] = 1-p.sum(axis=1)
    return mass/mass.sum(), p, np.exp(1j*(pi/4)*(e % 8))


def loaded(p, trial, h, k, t):
    # Coefficients of T and ST for one character of weight k.
    d = np.sqrt(p*p.T)
    d[SITE, SITE^3] *= 1-2*k/h
    a, b = trial.copy(), np.zeros_like(trial)
    for _ in range(t):
        a, b = -b, a+2*d@b
    return a, b, a+d@b


def directions(p, h, k, a, b, clean):
    # Aggregate identical directions using square-root multiplicities.
    v, work, dirty = [], [], []
    hold = np.sqrt(p.diagonal())[:, None]
    first = hold*(a+b)
    for d, sign, count in ((0, 1, 1), (1, 1, 1), (2, 1, 1),
                           (3, 1, h-k), (3, -1, k)):
        if not count:
            continue
        j = SITE^d
        scale = sqrt(count/h) if d == 3 else 1.
        q = scale*np.sqrt(p[SITE, j])[:, None]
        arc = q*a+sign*scale*np.sqrt(p[j, SITE])[:, None]*b[j]
        work.append(arc)
        v.append(q*arc)
        if d:
            dirty.append(-arc+q*(clean+first)/(1+hold))
    assert np.max(abs(sum(v)-clean)) < 1e-10
    return np.hstack(work), np.hstack(dirty)


def raw(p, h, k, l, a, b):
    # Trace the entire partner after transforming its h free bits.
    # Average over the outgoing site character of weight l. The second
    # block gives the variance for the shared flip directions.
    g, f = 1-2*k/h, 1-2*l/h
    sigma = sqrt((1-g*g)*(1-f*f)/(h-1)) if h > 1 else 0.
    m = np.ones((4, 4))
    m[SITE, SITE^3] = sqrt(h)
    u = (m*np.sqrt(p))[:, :, None]*a[:, None, :]
    v = (m*np.sqrt(p.T))[:, :, None]*b[None, :, :]
    mean = u+v
    mean[SITE, SITE^3] = f*(g*u[SITE, SITE^3]+v[SITE, SITE^3])
    center = np.zeros_like(u)
    center[SITE, SITE^3] = sigma*u[SITE, SITE^3]
    return np.hstack((mean.reshape(4, -1), center.reshape(4, -1)))


def square(x):
    return x@x.conj().T


def compression(h, damage, t, r, start, w1, w2):
    mu, _, phase = problem(h, damage, HOT)
    _, p, _ = problem(h, damage, w1)
    nu, q, _ = problem(h, damage, w2)
    counts = np.array([comb(h, k)*2.**(-h) for k in range(h+1)])
    density = {key: np.zeros((h+1, 4, 4), complex)
               for key in ('partner', 'directions', 'return', 'flagged', 'unloaded')}
    diag = start == 'dephased'
    initial = (np.diag(np.sqrt(mu)) if diag else
               (np.sqrt(mu)*(phase if start == 'phase' else 1))[:, None])
    for k in range(h+1 if diag else 1):
        a, b, clean = loaded(p, initial*sqrt(counts[k] if diag else 1.), h, k, t)
        dirs, dirty = directions(p, h, k, a, b, clean)
        density['directions'][k] += square(dirs)
        density['return'][k] += square(clean)
        density['unloaded'][k] += square(dirty)
        for l, scale in enumerate(counts):
            density['partner'][l] += scale*square(raw(p, h, k, l, a, b))
            density['flagged'][l] += scale*square(raw(p, h, k, l, a-clean, b))
    results = {}
    for key, rho in density.items():
        out = np.zeros(4)
        ground = np.sqrt(nu)@rho[0]@np.sqrt(nu)
        for l, block in enumerate(rho):
            a, b, clean = loaded(q, np.eye(4), h, l, r)
            dirs, _ = directions(q, h, l, a, b, clean)
            terms = dirs.reshape(4, -1, 4)
            out += np.einsum('jak,kl,jal->j', terms, block, terms.conj()).real
        assert out.min() > -1e-10
        assert abs(out.sum()-np.trace(rho, axis1=1, axis2=2).sum()) < 1e-10
        results[key] = np.r_[ground.real, out]
    for key in ('partner', 'directions', 'flagged', 'unloaded'):
        assert abs(results[key][1:].sum() +
                   (results['return'][1:].sum() if key in ('unloaded', 'flagged') else 0) - 1) < 1e-10
    return results


def direct(h, damage, t, r, start, w1, w2):
    # Uncompressed words and all h+3 directions, including the hold.
    n = 4 << h
    x = np.arange(n)
    syn = x % 4
    mask = [0, 1, 2]+[3^(4<<i) for i in range(h)]
    y = x[:, None]^np.array(mask)
    mu, _, phase = problem(h, damage, HOT)
    nu, _, _ = problem(h, damage, w2)

    def run(w, vec, length):
        _, p, _ = problem(h, damage, w)
        root = np.sqrt(p[syn[:, None], y % 4]/np.array([1]*3+[h]*h))[:, :, None]
        arc = root*vec[:, None, :]
        for _ in range(length):
            updated = 2*root*(root*arc).sum(axis=1, keepdims=True)-arc
            arc = updated[y, np.arange(len(mask))]
        return arc, root

    def partner(arc):
        data = np.zeros((n, n, arc.shape[-1]), complex)
        data[x[:, None], y] = arc
        return data.reshape(n, -1)

    z = np.sqrt(mu[syn]/2**h)
    initial = np.diag(z) if start == 'dephased' else (z*(phase[syn] if start == 'phase' else 1))[:, None]
    dirs, root = run(w1, initial, t)
    clean = (root*dirs).sum(axis=1)
    failure = dirs-root*clean[:, None, :]
    u = root.copy()
    u[:, 0] += 1
    unloaded = 2*u*(u*dirs).sum(axis=1, keepdims=True)/(u*u).sum(axis=1, keepdims=True)-dirs
    assert np.max(abs(unloaded[:, 0]-clean)) < 1e-12
    records = {'partner': partner(dirs), 'directions': dirs.reshape(n, -1),
               'return': clean, 'flagged': partner(failure), 'unloaded': unloaded[:, 1:].reshape(n, -1)}
    result = {}
    for name, vec in records.items():
        out, _ = run(w2, vec, r)
        hit = (abs(out)**2).sum(axis=(1, 2)).reshape(-1, 4)
        assert np.max(abs(hit-hit[0])) < 1e-11
        result[name] = np.r_[np.linalg.norm(np.sqrt(nu[syn]/2**h)@vec)**2, hit.sum(axis=0)]
    return result


def report(h, d, t, r, a, b, pay, start):
    result = compression(h, d, t, r, start, a, b)
    mu = problem(h, d, HOT)[0]
    p, q = (problem(h, d, w)[1] for w in (a, b))
    reference = mu@np.linalg.matrix_power(p, t)@np.linalg.matrix_power(q, r)
    unbroken = compression(h, d, t+r, 0, start, b, b)['directions'][1:]
    print('clock', h, d, t, r, start, a == b, 'stop, classical, long second alone',
          *(round(x@pay, 12) for x in (mu, reference, unbroken)))
    for name, row in result.items():
        print(name, 'joint mass, ground, first sector, verified',
              ' '.join(f'{x:.12g}' for x in (row[1:].sum(), row[0], row[1], row[1:]@pay)))


def isolated():
    # Each isolated 60-site block reduces to correct and wrong parity.
    g = lambda w: np.sqrt([1, w])/sqrt(1+w)
    v = g(HOT)*[1, np.exp(1j*pi/4)]
    for w in (HOT, COLD):
        p = np.outer(g(w), g(w))
        q = np.eye(2)-p
        for other in (HOT, COLD):
            r = np.eye(2)-np.outer(g(other), g(other))
            lower = np.linalg.norm(q@v)-np.linalg.norm(q-r, ord=2)
            assert lower > .113
            values = [np.linalg.norm(r@(p+np.exp(1j*t)*q)@v)
                      for t in np.linspace(0, 2*pi, 4097)]
            assert min(values) >= lower-1e-12
            print('isolated', w, other, 'amplitude floor, sampled minimum',
                  round(lower, 12), round(min(values), 12))


def main():
    isolated()
    cases = 0
    for h, damage in ((1, None), (2, 31), (3, 0)):
        for w in (HOT, COLD):
            for start in ('phase', 'plain', 'dephased'):
                t, r = (9, 14)
                full = direct(h, damage, t, r, start, HOT, w)
                test = compression(h, damage, t, r, start, HOT, w)
                for key in full:
                    assert np.max(abs(test[key]-full[key])) < 1e-11
                    cases += 1
                # A fresh load and one step give the classical marginal.
                one = compression(h, damage, 1, 1, start, HOT, w)
                classical = problem(h, damage, HOT)[0]@problem(h, damage, HOT)[1]@problem(h, damage, w)[1]
                for key in ('directions', 'partner'):
                    assert np.max(abs(one[key][1:]-classical)) < 1e-11
    print('direct records checked', cases)
    for w in (HOT, COLD):
        report(1, None, 9, 14, HOT, w, np.eye(4)[0], 'phase')
    for decorated in (False, True):
        assert np.array_equal(PAY, sectors(decorated))
    for d in (0, 31):
        for w in (HOT, COLD):
            for start in ('phase', 'dephased', 'plain'):
                report(59, d, 61, 122, HOT, w, PAY, start)


if __name__ == '__main__':
    main()
