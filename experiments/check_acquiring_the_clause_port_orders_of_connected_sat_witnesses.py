"""Direct shifted oracle amplitudes, exact query frontiers and native lifts from compressed layouts."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from random import Random

import numpy as np

from acquiring_the_clause_port_orders_of_connected_sat_witnesses import (
    ball_kernel, blind_edit_volume, cell_distribution, classical_exact, conditional_weight_counts,
    covering_boxes, decode_layout, encode_layout, multiply_counts, quantum_interval,
)
from check_four_terminals_for_pinned_plane_matchings import prism_source
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms, solution_words
from correctable_bell_outcomes_on_cubic_sat_links import CubicBellLinks
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from regular_completions_on_half_clique_permissions import half_set_from_color


def code(cells):
    logical = (*product((0,1),repeat=cells),(2,)*cells)
    return np.repeat(np.array(logical,dtype=np.int64),6,axis=1)


def classical_controls():
    counts = Counter()
    for r in (1,2):
        m = 6*r
        words = code(r)
        for q in range(m+1):
            best = max(max(Counter(tuple(x[j] for j in seen) for x in words).values())
                       for seen in combinations(range(m),q))
            assert classical_exact(r,q)==F(best,3**(m-q))
            counts["classical address menus"] += comb(m,q)
        hist = Counter()
        for k in range(0,3**m,8192):
            ids = np.arange(k,min(k+8192,3**m),dtype=np.int64)
            trits = (ids[:,None]//(3**np.arange(m)))%3
            distance = np.min(np.count_nonzero(trits[:,None,:]!=words[None,:,:],axis=2),axis=1)
            hist.update(dict(enumerate(np.bincount(distance,minlength=m+1).tolist())))
        assert blind_edit_volume(r)==[hist[i] for i in range(m+1)]
        counts["complete blind edit words"] += 3**m
    for r in range(1,5):
        logical = {(*x,) for x in product((0,1),repeat=r)} | {(2,)*r}
        for d in range(1,r+1):
            # A d-dimensional subspace obtained by repeating each pivot in its assigned cells.
            flat = {tuple(x[j%d] for j in range(r)) for x in product(range(3),repeat=d)}
            assert len(flat & logical)==2**d+1
            assert classical_exact(r,6*r-d,True)==F(len(flat&logical),len(flat))
            counts["linear-sketch attainments"] += 1
    return counts


def quantum_controls():
    omega = np.exp(2j*np.pi/3)
    n = 6
    frequencies = np.array(list(product(range(3),repeat=n)))
    weight = np.count_nonzero(frequencies,axis=1)
    target = code(1)
    labels = np.array([3**(n-1-i) for i in range(n)])
    counts = Counter()
    for budget in range(n+1):
        allowed = frequencies[weight<=budget]
        restricted = omega**(-(target@allowed.T)%3)/np.sqrt(3**n)
        gram = restricted @ restricted.conj().T
        eigen,vecs = np.linalg.eigh(gram)
        lower,upper = quantum_interval(1,budget)
        assert float(lower)-1e-12 <= eigen[-1] <= float(upper)+1e-12
        amps = restricted.conj().T @ vecs[:,-1]/np.sqrt(eigen[-1])
        schedule = np.zeros((len(allowed),budget,2),dtype=np.int64)
        for k,u in enumerate(allowed):
            for slot,site in enumerate(np.flatnonzero(u)):
                schedule[k,slot] = site,u[site]
        for alpha in frequencies[::23]:
            charged_phase = np.sum(alpha[schedule[:,:,0]]*schedule[:,:,1],axis=1)
            assert np.all(charged_phase%3 == (allowed@alpha)%3)
            state = np.zeros(3**n,dtype=np.complex128)
            state[allowed@labels] = amps*omega**(charged_phase%3)
            out = np.fft.fftn(state.reshape((3,)*n)).reshape(-1)/np.sqrt(3**n)
            indices = ((target+alpha)%3)@labels
            success = np.sum(abs(out[indices])**2)
            assert abs(success-eigen[-1])<1e-12
            counts["explicit qutrit oracle amplitudes"] += len(out)
        counts["direct Fourier entries"] += restricted.size
    for r in range(1,7):
        words = code(r)
        dist = np.count_nonzero(words[:,None,:]!=words[None,:,:],axis=2)
        m = 6*r
        conditionals = [np.cumsum(conditional_weight_counts(r,k),dtype=object).tolist() for k in range(r+1)]
        previous = F()
        for t in range(m+1):
            lo,hi = quantum_interval(r,t)
            values = np.array([float(F(ball_kernel(m,t,j),3**m)) for j in range(m+1)])
            direct = np.linalg.eigvalsh(values[dist])[-1]
            assert float(lo)-1e-11<=direct<=float(hi)+1e-11
            baseline = F(ball_kernel(m,t,0),3**m)
            ceiling = max(F(p[t],3**(5*r)) for p in conditionals)
            assert lo<=ceiling and hi>=baseline and hi>=previous
            assert (hi==1)==(t==m)
            counts["finite spectral and quotient bounds"] += 1
            previous = lo
    for tag in range(3):
        counts1 = cell_distribution(tag)
        direct = Counter(sum(i!=0 for i in u) for u in product(range(3),repeat=6) if sum(u)%3==tag)
        assert counts1 == tuple(direct[j] for j in range(7)) and sum(counts1)==3**5
        for k in range(6):
            assert sum(comb(j,k)*x for j,x in enumerate(counts1))*3**k == 3**5*comb(6,k)*2**k
            counts["matched cell factorial moments"] += 1
    # Exact rational Rayleigh controls for both cube character signs in the central window.
    for r in (6,12,24,48,96):
        t = 4*(r-1)+isqrt(4*(r-1)//3)
        m = 6*r
        central = F(ball_kernel(m,t,0),3**m)
        lo,hi = quantum_interval(r,t)
        other = []
        for sign in (1,-1):
            cell = tuple(comb(6,j)*(2**j+sign*(-1)**j) for j in range(7))
            poly = [1]
            for _ in range(r):
                poly = multiply_counts(poly,cell)
            other.append(F(sum(poly[:t+1]),3**m))
        assert hi>=max(other)>central and r*r*(lo-central)<F(1,100)
        counts["central spectral improvements"] += 1
    return counts


def compressed_and_native():
    rng = Random(303401)
    base = solution_words(prism_source(6))
    x0,x1 = [x for x in base if not x&1]
    x2, = [x for x in base if x&1]
    # At clause j the affine trit map below sends the three named true ports to 0,1,2.
    trits = [tuple(base[x][j].bit_length()-1 for x in (x0,x1,x2)) for j in range(6)]
    assert all(set(row)=={0,1,2} for row in trits)
    counts = Counter()
    for k in range(1,6):
        centers = covering_boxes(k)
        for word in product(range(3),repeat=k):
            assert any(all((a-b)%3<2 for a,b in zip(c,word)) for c in centers)
        counts["explicit ternary cover words"] += 3**k
    for r in (1,2,4,13,30):
        rows = joined_prisms(r)
        for trial in range(9):
            actual = tuple(rng.randrange(3) for row in rows)
            slope = tuple((b-a)%3 for a,b,c in trits)*r
            layout = tuple(s*t%3 for s,t in zip(slope,actual))
            msg = encode_layout(layout,min(4,r))
            guessed = decode_layout(msg,r,min(4,r))
            residual = [(g-t)%3 for g,t in zip(guessed,layout)]
            assert all(len(set(residual[j:j+6]))==1 and residual[j]<2 for j in range(0,6*r,6))
            rotated = tuple(row[-k:]+row[:-k] for row,k in zip(rows,actual))
            compiled = CubicBellLinks(rotated)
            ports = [(trits[j%6][0]+slope[j]*g)%3 for j,g in enumerate(guessed)]
            raw = sum(1<<(3*j+s) for j,s in enumerate(ports))
            source = compiled.unrepeat(raw)
            assert source is not None and compiled.singleton(raw)
            counts["literal compressed port records"] += len(rows)
            if r<=2 and trial==0:
                host = CubicOccurrenceCompletion(rotated)
                chosen = {v for v in range(len(rows)) if source>>v & 1}
                colors = host.lift(chosen,rng)
                assert host.decode(colors)==chosen
                factor,half = half_set_from_color(host.graph,colors)
                native,nrows,loss = packed_native_word(len(host.graph),half,factor)
                assert host.pins<=factor and native.sites>0 and loss==0
                counts["complete rotated native words"] += 1
                counts["perfect numbered rows"] += nrows
    return counts


if __name__=="__main__":
    for test in (classical_controls,quantum_controls,compressed_and_native):
        print(test.__name__,dict(test()),flush=True)
