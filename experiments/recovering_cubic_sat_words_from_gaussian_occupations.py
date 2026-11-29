"""One-mode-only deterministic witness recovery and exact diagonal Gaussian product moments."""

from fractions import Fraction
from math import ceil, prod

from boundary_spin_word import determinant
from recovering_cubic_sat_words_from_independent_clause_tables import ClauseProductSearch, floor_log2


def squared_product_moment(covariance,factors):
    """Wick Pfaffian squared, for Gamma[2i,2i+1] = E[1-2 n_i] and rational local tests."""
    size = 2*len(factors)
    if len(covariance) != size or any(len(row) != size for row in covariance):
        raise ValueError("expected two Majorana coordinates per measured mode")
    alpha = []
    scales = []
    for a,b in factors:
        if a < 0 or b < 0:
            raise ValueError("expected nonnegative diagonal factors")
        if a+b == 0:
            return Fraction(0)
        alpha.append(Fraction(a+b,2))
        scales.extend((Fraction(a-b,a+b),1))
    matrix = [[scales[i]*x*scales[j] for j,x in enumerate(row)] for i,row in enumerate(covariance)]
    for i in range(0,size,2):
        matrix[i][i+1] += 1
        matrix[i+1][i] -= 1
    return prod(alpha)**2 * determinant(matrix)


class GaussianOccupationSearch:
    def __init__(self,rows,occupations):
        self.p = tuple(map(Fraction,occupations))
        if len(self.p) != 3*len(rows) or any(not 0 <= p <= 1 for p in self.p):
            raise ValueError("supply the one-mode probability of every original occurrence")
        tables = []
        for j in range(len(rows)):
            group = self.p[3*j:3*j+3]
            tables.append(tuple(prod(p if w>>i & 1 else 1-p for i,p in enumerate(group)) for w in range(8)))
        self.local = ClauseProductSearch(rows,tables)
        self.baseline = tuple(sum(int(self.p[3*j+i] > Fraction(1,2))<<i for i in range(3))
                              for j in range(len(rows)))

    def radius(self,edits,rho,total_error=0):
        rho = self.local.mass_floor(rho)
        total_error = Fraction(total_error)
        if not isinstance(edits,int) or edits < 0 or total_error < 0:
            raise ValueError("supply a nonnegative integer edit budget and nonnegative marginal error")
        moment_sq = prod(1+3*min(p,1-p) for p in self.p)
        data_bound = edits+floor_log2(moment_sq/rho**2)//2+ceil(5*total_error/2)
        uniform_bound = (331*edits-115*floor_log2(rho))//7 + ceil(5*total_error)
        return min(self.local.source.m,data_bound,uniform_bound)

    def near(self,edits,rho,total_error=0):
        return self.local.search_ball(self.baseline,self.radius(edits,rho,total_error))

    def heavy(self,rho):
        """Use the exact-one entropy bound to list at most rho^(-13/12) raw candidates."""
        rho = self.local.mass_floor(rho)
        factors = []
        for group in self.local.occurrences:
            p = [self.p[3*j+i] for j,i in group]
            factors.append((prod(1-x for x in p),prod(p)))
        suffix = [Fraction(1)]*(len(factors)+1)
        for i in reversed(range(len(factors))):
            suffix[i] = max(factors[i])*suffix[i+1]
        # On the entire repeated cube the sum of the cube roots of these products is at most one.
        stack = [(0,0,Fraction(1))]
        nodes = leaves = 0
        threshold = rho**13
        while stack:
            i,word,mass = stack.pop()
            nodes += 1
            if (mass*suffix[i])**4 < threshold:
                continue
            if i == len(factors):
                leaves += 1
                if self.local.source.singleton(self.local.source.repeated(word)):
                    return word,nodes,leaves
                continue
            for b in sorted(range(2),key=factors[i].__getitem__):
                stack.append((i+1,word | (b<<i),mass*factors[i][b]))
        return None,nodes,leaves
