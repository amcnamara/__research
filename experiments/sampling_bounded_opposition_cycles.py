"""Decode arbitrary opposed matching cycles and draw the full physical law at a certified host rate."""

from fractions import Fraction as F

from affine_physical_xor_path import sites
from coarse_xor_parent_bridges import selector_envelope
from sampling_neutral_grid_faces import FacePath
from xor_output_parity_path import from_parity_clauses


def matching_cycles(width, first, last):
    """Return an origin and one independent orientation generator per alternating cycle."""
    if width <= 0 or width % 2:
        raise ValueError("two perfect matchings need a positive even width")
    adjacent = [[] for _ in range(width)]
    pairs = tuple(map(tuple, first))
    for layer in (pairs, last):
        seen = set()
        for v, w in layer:
            if v == w or v not in range(width) or w not in range(width) or v in seen or w in seen:
                raise ValueError("each matching must use distinct pairs covering every site")
            seen.update((v, w))
            adjacent[v].append(w)
            adjacent[w].append(v)
        if len(seen) != width:
            raise ValueError("a matching leaves an uncovered site")
    orient = {}
    component = {}
    masks = []
    for v in range(width):
        if v in orient:
            continue
        j = len(masks)
        masks.append(0)
        queue = [v]
        orient[v] = 0
        for site in queue:
            component[site] = j
            for w in adjacent[site]:
                if w in orient:
                    assert orient[w] != orient[site]
                else:
                    orient[w] = 1-orient[site]
                    queue.append(w)
    origin = 0
    for i, (v, _) in enumerate(pairs):
        origin |= orient[v] << i
        masks[component[v]] |= 1 << i
    return pairs, origin, tuple(masks)


def rate_bounds(repeats, coupling, spacer, penalty=None):
    """Return the fixed-word closed rate and one path site's zone rate at the stronger selector envelope."""
    lam = F(1, 1 << 96) if penalty is None else F(penalty)
    if min(repeats, coupling, spacer) < 1 or not 0 < lam <= 1:
        raise ValueError("expected positive compiler strengths and a valid work penalty")
    xi = lam**max(1, (2*coupling)//5-5)
    theta = F(3, 1024**(spacer+1)-1)
    zeta = 1204*xi+(8072*repeats+max(2016*repeats, (32*coupling+1010)*repeats+2))*theta
    return zeta, 120*xi+1008*repeats*theta


class OppositionCycles(FacePath):
    def __init__(self, path, first, last, cutoff=None):
        pairs, origin, generators = matching_cycles(len(path.stage.edge_groups), first, last)
        if cutoff is not None and cutoff < 0:
            raise ValueError("the maximum local cycle length must be nonnegative")
        local, long = [], []
        for mask in generators:
            (local if cutoff is None or 2*mask.bit_count() <= cutoff else long).append(mask)
        super().__init__(path, pairs, origin, local+long, len(long))
        st = path.stage
        xi = selector_envelope(st)
        self.rates = (xi,)*st.base.n+(st.theta,)*len(st.base.letters)
        self.lengths = tuple(2*m.bit_count() for m in self.generators)
        baseline = self.raw_word(0)
        self.coordinate = {v: (j, (baseline >> v) & 1)
                           for j, generator in enumerate(self.generators)
                           for i in sites(generator) for v in pairs[i]}

    def cycle_pins(self, pins):
        result = {}
        for v, b in pins.items():
            if v not in self.coordinate or b not in (0, 1):
                raise ValueError("invalid path parity pin")
            j, offset = self.coordinate[v]
            if result.setdefault(j, b ^ offset) != (b ^ offset):
                return None
        return result


def from_opposition_cycle_clauses(clauses, spacer, demand_after, first, last, parent_pins=None,
                                  cutoff=None, demand_step=None):
    """The two matching lists use printed parent-ID pairs for their physical parity sites."""
    raw = from_parity_clauses(clauses, spacer, demand_after, {}, parent_pins, demand_step)
    st, names = raw.stage, raw.body.parent_ids
    index = {frozenset(names[j] for j in st.scopes[i]): i for i in range(len(st.edge_groups))}
    def numbered(layer):
        return [(index[frozenset(v)], index[frozenset(w)]) for v, w in layer]
    return OppositionCycles(raw, numbered(first), numbered(last), cutoff)
