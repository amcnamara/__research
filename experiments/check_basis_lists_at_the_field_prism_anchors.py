"""Exhaust small field lists and exercise a full, unshortened scalar axis."""

from collections import Counter
from itertools import product

from basis_only_field_lists_at_the_prism_anchors import BasisLists, detectors
from check_correlated_erasures_at_the_paired_prism_threshold import (
    Q, field, forms, dist, candidates,
)
from decode_affine_prism_by_all_incident_lines import AffineDecoder
from deterministic_tensor_lists_for_affine_prism_votes import BinaryLists
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import Evaluation


def support():
    # Use the multiplicity of the nonzero forms to vary both corruptions and erasures.
    raw = AffineDecoder.printed(4,2,2,2)
    reader = BasisLists(raw, BinaryLists(Evaluation(4,7,2),1),
                        [i+2*j for i,j in forms],2,3)
    checked = 0
    for p,z,r,w in product(field,Q,field,Q):
        args = (z,field[p],w,field[r])
        assert reader.supports(*args) == FieldAnchors.supports(reader,*args)
        checked += 1
    lost = Counter()
    for u,v in product((*Q,None), repeat=2):
        cols = [tuple((None if i in (1,7,9) else
                       u if i%4 == z else v if i%4 == z^1 else field[1,z][i])
                      for i in range(16)) for z in Q]
        row = tuple(a for t in zip(*cols) for a in t)
        out,_ = reader.lists(row)
        for rec,vs in zip(cols,out):
            direct = {p for p in field if dist(field[p],rec) <= 13}
            assert vs == tuple(sorted(field[p] for p in direct))
            all_views = candidates(rec)
            assert direct <= all_views
            lost[len(all_views)-len(direct)] += 1
    assert sum(lost.values()) == 100 and lost[0] < 100
    print("support comparisons, extra all-view entries", checked, sorted(lost.items()))


def full():
    r = BasisLists.printed(64,1,2,1)
    q = r.q
    # Nonzero 1-by-1 symmetric tensor. Keep three arguments clean, put just
    # over the per-column budget in each of the remaining 61 in the same rows.
    true = tuple(h%2 for _ in range(q) for h in range(q) for _ in range(q))
    row = tuple(None if i//q < 3457 and i%q >= 3 else b for i,b in enumerate(true))
    assert dist(true,row) == 61*3457 < r.guarantee*len(row)
    guesses = list(r.proposals(row))
    assert guesses == [true]
    assert r.log["binary lists"] == 6*q and r.log["full candidates"] == 3
    print("unshortened axis", len(row), dist(true,row), dict(r.log))


def distances():
    for ell in (2,6,8,10,12):
        q = 1 << ell
        masks,d = detectors(q)
        weights = Counter(sum((h&v).bit_count() % 2 for h in masks)
                          for v in range(1,q))
        assert d == min(weights)
        assert masks[:ell] == tuple(1<<j for j in range(ell))
        print("field, charged, distinct, distance", q, len(masks), len(set(masks)), d)


if __name__ == "__main__":
    distances()
    support()
    full()
