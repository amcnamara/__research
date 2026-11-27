"""Exact raw-loss controls for the Fourier expansion, parity decoder and best responses."""

from itertools import combinations, product
from random import Random

from decoding_even_latin_clause_phases import Group


SIGNS = (-1, 1)
FLIPS = [(1, 1, 1)]*4 + [(-1, 1, 1), (1, -1, 1), (1, 1, -1), (-1, -1, -1)]
EVEN = [s for s in product(SIGNS, repeat=3) if s[0]*s[1]*s[2] == 1]


def minimize(x):
    return -1 if x > 0 else 1


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def term_parts(f, x):
    a,b,c = (s*t for s,t in zip(f,x))
    return a+b+c, a*b+a*c+b*c, a*b*c


def local_checks():
    for k in (1, 2, 3):
        for chosen in combinations(range(3), k):
            moment = sum(s[chosen[0]] * (s[chosen[1]] if k >= 2 else 1)
                         * (s[chosen[2]] if k == 3 else 1) for s in FLIPS)
            assert moment == (0 if k == 3 else 4)
    for f,x in product(product(SIGNS, repeat=3), repeat=2):
        u,q,t = term_parts(f,x)
        assert 8*(x == f) == 1+u+q+t
        losses = lambda flips: sum(tuple(a*b for a,b in zip(x,s)) == f for s in flips)
        assert 2*losses(FLIPS) == 2+u+q
        assert losses(EVEN) == int(t == 1)
    return 64


def row_certificates():
    d = 3
    words = list(product(SIGNS, repeat=d))
    for entries in product(SIGNS, repeat=d*d):
        mat = [entries[i*d:(i+1)*d] for i in range(d)]
        opt = max(sum(abs(dot(row, b)) for row in mat) for b in words)
        row_gain = max(sum(abs(dot(row, other)) for other in mat) for row in mat)
        assert row_gain*d*d >= opt*opt
    return 1 << (d*d)


def terms(group, corners):
    d = group.n
    h = [[0]*d for _ in range(3)]
    pair = {(a,b): [[0]*d for _ in range(d)] for a,b in combinations(range(3),2)}
    cells = []
    for (i,j),f in zip(product(group.sites, repeat=2),corners):
        sites = (i,j,group.add[i][j])
        cells.append((sites,f))
        for a in range(3):
            h[a][sites[a]] += f[a]
        for a,b in pair:
            pair[a,b][sites[a]][sites[b]] = f[a]*f[b]
    return h,pair,cells


def raw(cells, w):
    return sum(all(w[a][t] == f[a] for a,t in enumerate(sites)) for sites,f in cells)


def energy(h, pair, w):
    return (sum(dot(hh, x) for hh,x in zip(h,w))
            + sum(dot(w[a], [dot(row,w[b]) for row in table])
                  for (a,b),table in pair.items()))


def flip(w, signs):
    return tuple(tuple(z*s for z in layer) for layer,s in zip(w,signs))


def reduction_candidates(h, pair, menus):
    """Enumerate samples and signs. Score complete words after three best responses."""
    d = len(h[0])
    ab,ac,bc = pair[0,1], pair[0,2], pair[1,2]
    def sums(table):
        return {tuple(d*sum(row[j]*s for j,s in sample) for row in table) for sample in menus}
    t = len(menus[0])
    # All estimated sums have denominator t.
    afirst = {tuple(minimize(t*h[0][i]+b[i]+c[i]) for i in range(d))
              for b,c in product(sums(ab),sums(ac))}
    sampled_c = sums(bc)
    for a in afirst:
        hb = [h[1][j] + sum(ab[i][j]*a[i] for i in range(d)) for j in range(d)]
        bchoices = {tuple(minimize(t*hb[j]+c[j]) for j in range(d)) for c in sampled_c}
        for b in bchoices:
            c = tuple(minimize(h[2][k] + sum(a[i]*ac[i][k]+b[i]*bc[i][k]
                                              for i in range(d))) for k in range(d))
            yield (a,b,c)


def isolated_candidates(h, pair):
    d = len(h[0])
    for part in range(3):
        word = [(1,)*d for _ in range(3)]
        word[part] = tuple(map(minimize,h[part]))
        for s in product(SIGNS, repeat=3):
            if s[part] == 1:
                yield flip(word,s)
    for (a,b),table in pair.items():
        for bword in table:
            word = [(1,)*d for _ in range(3)]
            word[b] = bword
            word[a] = [minimize(dot(row,bword)) for row in table]
            for s in product(SIGNS,repeat=3):
                if s[a] == s[b]:
                    yield flip(word,s)


def ordinary_candidates(g, preferred):
    """Use only the ordinary (zero carry) sector; enumerate coset gauge signs."""
    halves = {g.add[i][i]: i for i in g.sites}
    rep = [min(g.add[i][h] for h in halves) for i in g.sites]
    gauge_index = [sorted(set(rep)).index(v) for v in rep]
    for i,j in product(g.sites, repeat=2):
        parts = []
        for part,(seed,base) in enumerate(((i,j),(j,i),(g.add[i][j],i))):
            relative = []
            for x in g.sites:
                anchor = g.add[seed][rep[g.add[x][g.neg[seed]]]]
                step = halves[g.add[anchor][g.neg[x]]]
                other = g.add[x][g.neg[base]]
                value = 1
                for r,s in product((base,g.add[base][step]),(other,g.add[other][step])):
                    u,v = ((g.add[r][s],g.neg[s]), (g.neg[r],g.add[r][s]), (r,s))[part]
                    value *= preferred[u*g.n+v]
                relative.append(value)
            parts.append([tuple(v*signs[gauge_index[t]] for t,v in enumerate(relative))
                          for signs in product(SIGNS, repeat=len(set(rep)))])
        yield from product(*parts)


def sampled_response_controls(h, pair, optimum, words, rng):
    """Use true signs on sampled sites and check the loss on each approximate response."""
    d = len(h[0])
    ab,ac,bc = pair[0,1],pair[0,2],pair[1,2]
    a0,b0,c0 = optimum
    nonoptimal = 0
    for t in (1,2,3):
        for _ in range(4):
            bsites,csites,next_cs = [[rng.randrange(d) for _ in range(t)] for _ in range(3)]
            exact_a = [h[0][i]+dot(ab[i],b0)+dot(ac[i],c0) for i in range(d)]
            estimate_a = [t*h[0][i] + d*(sum(ab[i][j]*b0[j] for j in bsites)
                                         +sum(ac[i][k]*c0[k] for k in csites)) for i in range(d)]
            a = tuple(map(minimize,estimate_a))
            err_a = sum(abs(ae-t*at) for ae,at in zip(estimate_a,exact_a))
            assert t*dot(exact_a,a) <= t*min(dot(exact_a,x) for x in words)+2*err_a
            exact_b = [h[1][j]+sum(a[i]*ab[i][j] for i in range(d))+dot(bc[j],c0)
                       for j in range(d)]
            estimate_b = [t*(h[1][j]+sum(a[i]*ab[i][j] for i in range(d)))
                          +d*sum(bc[j][k]*c0[k] for k in next_cs) for j in range(d)]
            b = tuple(map(minimize,estimate_b))
            err_b = sum(abs(be-t*bt) for be,bt in zip(estimate_b,exact_b))
            assert t*dot(exact_b,b) <= t*min(dot(exact_b,x) for x in words)+2*err_b
            exact_c = [h[2][k]+sum(a[i]*ac[i][k]+b[i]*bc[i][k] for i in range(d))
                       for k in range(d)]
            c = tuple(map(minimize,exact_c))
            assert dot(exact_c,c) == min(dot(exact_c,x) for x in words)
            regret = energy(h,pair,(a,b,c))-energy(h,pair,(a0,b0,c0))
            assert 0 <= t*regret <= 2*(err_a+err_b)
            nonoptimal += regret > 0
    return nonoptimal


def solve_control(moduli, rng, planted):
    g = Group(moduli)
    d,m = g.n,g.n*g.n
    words = list(product(SIGNS,repeat=d))
    witness = tuple(rng.choice(words) for _ in range(3))
    corners = []
    for i,j in product(g.sites,repeat=2):
        local = (witness[0][i],witness[1][j],witness[2][g.add[i][j]])
        allowed = [v for v in product(SIGNS,repeat=3) if not planted or v != local]
        corners.append(rng.choice(allowed))
    preferred = [-f[0]*f[1]*f[2] for f in corners]
    h,pairs,cells = terms(g,corners)
    def errors(w):
        return sum(w[0][i]*w[1][j]*w[2][k] != s for ((i,j,k),_),s in zip(cells,preferred))

    min_energy, min_loss, min_err = 9*m, m+1, m+1
    for w in product(words,repeat=3):
        loss, e, low = raw(cells,w), errors(w), energy(h,pairs,w)
        assert 8*loss == low + 2*e
        if low < min_energy:
            min_energy, optimum = low, w
        min_loss, min_err = min(min_loss,loss), min(min_err,e)
    dsites = range(d)
    full = [tuple(zip(dsites,v)) for v in words]
    census = list(reduction_candidates(h,pairs,full))
    assert min(energy(h,pairs,w) for w in census) == min_energy
    sparse = [((i,s),) for i,s in product(dsites,SIGNS)]
    trial = min(reduction_candidates(h,pairs,sparse), key=lambda w: energy(h,pairs,w))
    sampled_gap = energy(h,pairs,trial) - min_energy
    assert sampled_gap >= 0
    phase = set(ordinary_candidates(g,preferred))
    best_phase = min(raw(cells,w) for w in phase)
    assert 4*best_phase <= min(errors(w) for w in phase) <= 13*min_err
    isolated = min(raw(cells,w) for w in isolated_candidates(h,pairs))
    if planted:
        e = errors(witness)
        assert energy(h,pairs,witness) == -2*e and min_loss == 0
        quad = min(raw(cells,flip(w,s)) for w in census for s in FLIPS)
        sparse_raw = min(raw(cells,flip(trial,s)) for s in FLIPS)
        assert 8*quad <= m-e
        assert 16*sparse_raw <= 2*(m-e)+sampled_gap
        assert 108*min(quad,best_phase) <= 13*m
        assert 72*m*isolated <= 9*m*m-e*e
    return len(words)**3, sampled_response_controls(h,pairs,optimum,words,rng)


if __name__ == '__main__':
    local = local_checks()
    matrices = row_certificates()
    rng = Random(824)
    count = regret_cases = 0
    for moduli,repeats in [((2,),6),((3,),12),((4,),3),((2,2),2)]:
        for t in range(repeats):
            n,regrets = solve_control(moduli,rng,t != 0)
            count += n
            regret_cases += regrets
    print('Local raw and flip cases, exhaustive signed matrices:', local, matrices)
    assert regret_cases > 0
    print('Full-word expansions, sampled responses with positive regret:', count, regret_cases)
