"""Check the two-sign equality stars, hub spectra, occurrence charges and frozen-prior control."""

from collections import Counter
from math import e, exp, log, log1p
from random import Random

import numpy as np

from check_finite_temperature_replica_ports_at_the_native_sat_cap import equality_table, native_budget
from physical_replica_ports_on_the_bounded_occurrence_sat_meter import (
    complete_bipartite_edges, maximum_port_neighborhood, permutation_edges, port_layout, signed_scopes,
)
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target


def verify_hub_spectrum(n, degree, bound, rng):
    """A rounded Cholesky factor proposes an easily checked integer definiteness certificate."""
    adjacency = np.zeros((n,n),dtype=np.int64)
    for u,v in permutation_edges(n,degree,rng):
        adjacency[u,v] += 1
        adjacency[v,u] += 1
    assert np.all(adjacency.sum(axis=1)==degree)
    unit = np.eye(n,dtype=np.int64)
    # The witness represents B-I/4 where B has value one on constants.
    physical = n*(bound*unit-adjacency) + (degree+1-bound)
    scale = 1 << 18
    factor = np.linalg.cholesky(physical.astype(float)/n - .25*unit)
    lower = np.rint(scale*factor).astype(np.int64)
    # Bound every intermediate in the integer products and their row sums.
    entry = int(np.abs(lower).max())
    assert n*n*entry**2 + int(np.abs(physical).max())*scale**2 < 2**62
    residual = scale**2*physical - (n*(scale**2//4))*unit - n*(lower @ lower.T)
    max_entry = int(np.abs(residual).max())
    assert n*max_entry < 2**62
    worst = int(np.abs(residual).sum(axis=1).max())
    assert 4*worst < n*scale**2
    return n, degree, bound, worst/(n*scale**2)


def check_graph_and_ports(rng):
    reference = tuple(range(59))
    rows = [tuple(rng.sample(range(333),60)) for _ in range(260)]
    rows += [tuple(range(60))]*15
    for expanded in (False,True):
        sizes, original, meters = port_layout(333,reference,rows, private_frame=expanded)
        assert meters == port_layout(333,reference,rows[::-1],private_frame=expanded)[2]
        assert max(map(max,original+meters)) <= sum(sizes)
        assert all(len(set(scope))==60 for scope in original+meters)
        data = Counter(p for s in original for p in s)
        probes = Counter(p for s in meters for p in s)
        assert data.keys().isdisjoint(probes) and max(probes.values())==1
        assert max(data.values()) <= 1+int(expanded)
        source = maximum_port_neighborhood(expanded)
        counts = Counter(lit for _,a,b in source for lit in (a,b))
        assert all(counts[v]==counts[-v] for v in counts) and counts[1]==64
        signed = signed_scopes(source)
        target = odd_target(source,sorted(signed))
        bank = Counter((frozenset(map(abs,lits)),(target>>i)&1) for i,lits in enumerate(signed.values()))
        assert len(signed)==208 and sorted(bank.values()).count(24)==2
        for scope,sign in bank:
            if bank[scope,sign] < 24:
                assert bank[scope,sign]==1
                assert ((scope,1-sign) in bank) == expanded
        normalized = Counter()
        for u,v in complete_bipartite_edges(40 if expanded else 80):
            normalized[u] += 1
            normalized[v] -= 1
        assert all(v==0 for v in normalized.values())


def charges():
    L = log(1/float(equality_table()))
    a = 13.5*L - 2*log(256)
    z = min(32*L-log(256)-122,40*L-2*log(256)-122,20*L-2*log(256)-61)
    c,noise,_,rounding,_ = native_budget()
    small = 140*log1p(exp(-z))
    large = .1-140*log1p(exp(20-a))
    valid = e*(5*e)**4/200**3
    assert valid < .012 and z>24.9505 and large>.0999
    assert c-small-noise-rounding>.0002374
    return valid, z, small, large, c-small-noise-rounding


if __name__=="__main__":
    rng = Random(308187)
    check_graph_and_ports(rng)
    print("Small-set first moment, defect charge and remaining native margins",charges(),flush=True)
    for size,degree,bound in ((257,80,20),(263,40,13),(541,40,13)):
        print("Certified finite hub and exact residual upper bound",
              verify_hub_spectrum(size,degree,bound,rng),flush=True)
