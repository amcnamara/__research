"""Find connected native guard bags, certified permutation crossings and two-site minors."""

from fractions import Fraction
from itertools import combinations

from coherent_named_orientations_on_guarded_covers import flat_paired_cover
from lifting_native_nae_with_small_pair_correlation_error import positive_definite
from local_terms_on_guarded_matching_covers import LocalGuardLaw,source_clauses
from sampling_the_full_weighted_guard_cover import recover_cells


def permutation_order(rows,t,banks):
    """Print each bank arc as two consecutive distinct guards in its actual clause batch."""
    result = list(rows)
    s = 2*t
    if len(banks)*s>len(rows):
        raise ValueError("too many banks for the given print")
    for j,f in enumerate(banks):
        if sorted(f)!=list(range(t)):
            raise ValueError("expected an actual permutation")
        group = rows[j*s:(j+1)*s]
        result[j*s:(j+1)*s] = [group[i] for u in range(t) for i in (2*u,2*f[u]+1)]
    return tuple(result)


def square_order(side, repeats=2):
    if type(side) is not int or side<2:
        raise ValueError("square side must be at least two")
    t = side**2
    banks = [[] for _ in range(4)]
    for u in range(t):
        x,y = divmod(u,side)
        images = ((x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1))
        for bank,(a,b) in zip(banks,images,strict=True):
            bank.append((a%side)*side+b%side)
    rows = source_clauses(flat_paired_cover(2*t,repeats))
    return permutation_order(rows,t,banks),6*t


def emission_owners(law,emitted):
    """Assign each directed wire packet to its starting copy, and each logical packet locally."""
    owners = {v:emitted(v) for v,color in law.colors.items() if color[0]==2}
    for p,color in law.colors.items():
        if color[0]!=3:
            continue
        starts = [v for _,port,_,_,v in law.adjacency[p] if port==1]
        if starts:
            v, = starts
            owners[p] = owners[v]
        else:
            owner, = {owners[v] for *_,v in law.adjacency[p]}
            owners[p] = owner
    return owners


class NativeBags:
    def __init__(self,rows,n):
        cells = recover_cells(rows,n)
        self._read(LocalGuardLaw(rows,n),cells,cells.emitted)

    @classmethod
    def designated(cls,law,cells,emitted):
        """Read a designated guard block inside a combined law; all exterior neighbors remain visible."""
        obj = cls.__new__(cls)
        obj._read(law,cells,emitted)
        return obj

    def _read(self,law,cells,emitted):
        self.cells,self.law = cells,law
        self.banks = []
        t = cells.count
        for first in range(0,len(cells.clauses),2*t):
            batch = cells.clauses[first:first+2*t]
            a,b = batch[::2],batch[1::2]
            if len(set(a))==len(set(b))==t:
                mapping = dict(zip(a,b,strict=True))
                self.banks.append(tuple(mapping[i] for i in range(t)))
            else:
                self.banks.append(None)
        owners = emission_owners(law,emitted)
        self.owner = {v:c for v,c in owners.items() if c is not None}
        self.bags = [set() for _ in range(t)]
        for v,c in self.owner.items():
            self.bags[c].add(v)
        self.adj = {v:tuple(row[-1] for row in adj) for v,adj in law.adjacency.items()}
        self.edges = tuple((x,p) for x,p in law.pairs if x in self.owner and p in self.owner)
        load = 58*len(self.banks)+30
        for group in self.bags:
            if len(group)!=load:
                raise ArithmeticError("unequal native cell load")
            start = min(group)
            seen,work = {start},[start]
            while work:
                for v in self.adj[work.pop()]:
                    if v in group and v not in seen:
                        seen.add(v)
                        work.append(v)
            if seen!=group:
                raise ArithmeticError("disconnected native emission bag")

    def spectral_cut_bound(self,batches,gap=Fraction(9,10)):
        """Certify a strict unnormalized Laplacian gap, and return a native crossing floor."""
        t = self.cells.count
        if (type(gap) not in (int,Fraction) or gap<=0
                or not batches or len(set(batches))!=len(batches)):
            raise ValueError("distinct permutation batches and a positive gap are required")
        lap = [[0]*t for _ in range(t)]
        for j in batches:
            if not 0<=j<len(self.banks) or self.banks[j] is None:
                raise ValueError("requested batch does not realize a paired permutation")
            for u,v in enumerate(self.banks[j]):
                lap[u][u] += 1
                lap[v][v] += 1
                lap[u][v] -= 1
                lap[v][u] -= 1
        mat = [[lap[i][j]-lap[-1][j]-lap[i][-1]+lap[-1][-1]-gap*(1+(i==j))
                for j in range(t-1)] for i in range(t-1)]
        if not positive_definite(mat):
            return None
        return Fraction(t)*gap/(3*(4*len(batches)+gap))

    def crossing_matching(self,left):
        """Retain crossing edges with no original edge between the endpoints of different pairs."""
        edges = [e for e in self.edges if (e[0] in left)!=(e[1] in left)]
        chosen = []
        blocked = set()
        for a,b in edges:
            if a not in blocked and b not in blocked:
                chosen.append((a,b))
                blocked.update((a,b))
                blocked.update(self.adj[a])
                blocked.update(self.adj[b])
        return len(edges),tuple(chosen)

    def exterior_domains(self,edge):
        a,b = edge
        ids = tuple(v for v in self.adj[a] if v!=b)+tuple(v for v in self.adj[b] if v!=a)
        if len(set(ids))!=len(ids):
            raise ArithmeticError("a binary and ternary vertex have a common neighbor")
        return tuple((v,self.law.colors[v][0]) for v in ids)

    def pair_energy(self,edge,exterior):
        a,b = edge
        law = self.law
        result = []
        for x in range(2):
            binary = int(a in law.guards and x==0)
            for v in self.adj[a]:
                if v!=b:
                    c = law.pairs[a,v]
                    binary += c.weight*c.mismatch(x,exterior[v])
            row = []
            for y in range(3):
                energy = binary
                for u in self.adj[b]:
                    c = law.pairs[u,b]
                    energy += c.weight*c.mismatch(x if u==a else exterior[u],y)
                row.append(energy)
            result.append(tuple(row))
        return tuple(result)


def squared_minor_sum(energies,beta):
    """Exact determinant of the normalized square-root table times its transpose."""
    if type(beta) is not int or beta<=0 or beta%2:
        raise ValueError("an even positive beta gives rational squared-minor certificates")
    peak = max(map(max,energies))
    a,b = [[1<<((beta//2)*(peak-e)) for e in row] for row in energies]
    numerator = sum((a[i]*b[j]-a[j]*b[i])**2 for i,j in combinations(range(3),2))
    denominator = sum(x*x for row in (a,b) for x in row)**2
    return Fraction(numerator,denominator)


def normalized_energy_shape(energies):
    """Use row and column permutations and a common shift to share six-entry determinants."""
    baseline = min(map(min,energies))
    colpairs = list(zip(*energies,strict=True))
    def shape(reverse):
        cols = sorted(tuple(v-baseline for v in (col[::-1] if reverse else col)) for col in colpairs)
        return tuple(zip(*cols,strict=True))
    return min(shape(False),shape(True))
