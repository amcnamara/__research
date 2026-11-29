"""Encode a simple graph by pinning point values of one zero-sign projective quartet print."""

from itertools import combinations

from marked_temperature_response_of_native_parity_rows import COLD, parity_polynomials
from projective_line_native_profiles import ProjectiveLines
from sampling_signed_projective_line_quartets import complete_minimum_source_word


def sidon_names(count):
    """Greedily require every unordered pair of different names to have its own binary sum."""
    names, differences = [], set()
    candidate = 0
    while len(names) < count:
        new = {candidate ^ old for old in names}
        if differences.isdisjoint(new):
            names.append(candidate)
            differences.update(new)
        candidate += 1
    return tuple(names)


class PinnedCut:
    def __init__(self, vertices, edges):
        if type(vertices) is not int or vertices < 2:
            raise ValueError("expected at least two graph vertices")
        edges = [tuple(sorted(edge)) for edge in edges]
        if (any(len(edge)!=2 or any(type(i) is not int or not 0<=i<vertices for i in edge)
                or edge[0]==edge[1] for edge in edges) or len(set(edges))!=len(edges)):
            raise ValueError("expected distinct simple edges on the numbered vertices")
        self.edges = frozenset(edges)
        self.vertices = vertices
        self.bases = sidon_names(vertices)
        self.modes = 1 << (vertices-1).bit_length()
        self.length = 2*self.modes
        self.half = (1 << max(self.bases).bit_length())*self.length
        self.geometry = ProjectiveLines(self.half.bit_length())
        self.groups = [tuple(self.half + a*self.length + z for z in range(self.length)) for a in self.bases]
        self.pins = {}
        pairs = {self.bases[i]^self.bases[j]:(i,j) for i,j in combinations(range(vertices),2)}
        for d in range(1,self.half):
            pair = pairs.get(d//self.length)
            value = 0
            if pair in self.edges:
                value = 1
            elif pair is not None:
                i,j = pair
                k = d%self.length//2
                value = ((i^j)&k).bit_count()%2
            self.pins[d] = value
        free = {point for group in self.groups for point in group}
        for point in range(self.half,2*self.half):
            if point not in free:
                self.pins[point] = point%2
        self.baseline = sum(bit << (p-1) for p,bit in self.pins.items())
        self.baseline_loss = self.loss(self.baseline)

    def loss(self, word):
        return self.geometry.syndrome(word).bit_count()

    def coherent(self, cut):
        if len(cut)!=self.vertices or any(b not in (0,1) for b in cut):
            raise ValueError("provide one cut bit per vertex")
        return self.baseline | sum(bit << (p-1) for bit,group in zip(cut,self.groups) for p in group)

    def cut_size(self, cut):
        return sum(cut[i]!=cut[j] for i,j in self.edges)

    def round_cut(self, word):
        """Conditional-expectation rounding on the mean spin of each free cluster."""
        if any((word>>(p-1)&1)!=bit for p,bit in self.pins.items()):
            raise ValueError("word disagrees with a physical point pin")
        neighbors = [[] for _ in self.groups]
        for i,j in self.edges:
            neighbors[i].append(j)
            neighbors[j].append(i)
        means = [sum(1-2*(word>>(p-1)&1) for p in group) for group in self.groups]
        for i,others in enumerate(neighbors):
            means[i] = -self.length if sum(means[j] for j in others)>0 else self.length
        return tuple(int(v<0) for v in means)

    def native_word(self, cut, decorated):
        word = self.coherent(cut)
        sources = {p:word>>(p-1)&1 for p in range(1,self.geometry.order)}
        return complete_minimum_source_word(self.geometry.raw_rows(),decorated,sources)

    def physical_parameters(self, decorated):
        good, bad, mean_good, contrast = parity_polynomials(decorated).evaluate(COLD)
        lines = len(self.geometry.lines)
        return good, bad/good, lines*mean_good, contrast, 4*(19+6*int(decorated))*lines

    def cut_from_normalized_mean(self, estimate, decorated):
        _,_,fixed,contrast,physical_rows = self.physical_parameters(decorated)
        estimated_loss = (estimate*physical_rows-fixed)/contrast
        return round((self.baseline_loss-estimated_loss)/self.length**2)
