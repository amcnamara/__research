"""Assemble on the binary basis. Charge the resulting projected sets without decoding them."""

from collections import Counter
from functools import lru_cache
from itertools import product

from field_anchors_for_incident_prism_lists import FieldAnchors, combine, project
from majority_on_uniform_reached_regular_syndromes import cost


def walsh(a):
    scores = list(a)
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2*h):
            for j in range(i, i+h):
                x, y = scores[j], scores[j+h]
                scores[j], scores[j+h] = x+y, x-y
        h *= 2
    return scores


@lru_cache(maxsize=8)
def detectors(q):
    """All these masks are for pricing projections. Only basis masks call binary lists."""
    ell = q.bit_length()-1
    if ell <= 0 or 1 << ell != q:
        raise ValueError("power of two required")
    forms = [1 << j for j in range(ell)]
    # weight(x) at length n = 2^(n-number of detections), excluding x=0.
    weights = [0] + [q >> x.bit_count() for x in range(1, q)]
    for _ in range(7*ell):
        spectrum = walsh(weights)
        h = spectrum.index(min(spectrum))
        forms.append(h)
        for x in range(1, q):
            if not (x & h).bit_count() % 2:
                weights[x] *= 2
    assert sum(weights) < 1 << (6*ell)
    distance = 8*ell-(max(weights).bit_length()-1)
    assert distance > 2*ell
    return tuple(forms), distance


class BasisLists(FieldAnchors):
    """Same cost premise, changed proposal set. Reuse scoring and literal checks."""

    @property
    def basis(self):
        return tuple(1 << j for j in range(self.q.bit_length()-1))

    def lists(self, row):
        if len(row) != self.affine.outer.width:
            raise ValueError("field table size")
        masks, distance = detectors(self.q)
        counts = Counter(masks)
        total, choices = 0, []
        for z in range(self.q):
            received = row[z::self.q]
            bins = [self.binary.errors_and_erasures(tuple(
                None if a is None else (a & h).bit_count()%2 for a in received))
                    for h in self.basis]
            self.log["binary lists"] += len(bins)
            out = []
            for selection in product(*bins):
                v = tuple(sum(h*b for h,b in zip(self.basis,bits)) for bits in zip(*selection))
                if cost(received, v) <= 2*self.binary.radius*self.binary.width:
                    out.append(v)
            choices.append(tuple(sorted(out)))
            for h,n in counts.items():
                total += n*len({project(v,h) for v in out})
        # FieldAnchors.proposals uses 2 * second_return_value / q. Round up.
        return choices, (total*self.q + 2*distance-1)//(2*distance)

    def supports(self, z, v, w, anchor):
        for h in self.basis:
            a = self.field.form(z,h,self.length)
            u = combine([(a>>j)&1 for j in range(self.length)],
                        self.rows(anchor), self.field.mul)
            if self.evaluate(project(v,h),w) != u:
                return False
        return True
