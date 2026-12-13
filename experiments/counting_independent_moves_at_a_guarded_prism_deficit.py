"""Count guaranteed signed assignments without enumerating the move sets."""

from collections import Counter
from fractions import Fraction

from counting_legal_moves_on_two_mixed_prism_constants import ConflictPair, move_graphs
from two_route_marker_odds_without_counting_prism_completions import PairCoin


def ordered_sizes(graph):
    """Cutler-Radcliffe's sequence bound on every low-degree prefix.

    The coefficient for k is a lower bound for independent k-sets.
    Different prefixes can certify the same set. Use only their maximum.
    """
    degrees = sorted(map(len,graph.values()))
    lower = [1]+[0]*len(graph)
    for r,d in enumerate(degrees,1):
        if r<len(graph) and degrees[r]==d:
            continue
        num = den = 1
        for k,available in enumerate(range(r,0,-(d+1)),1):
            num *= available
            den *= k
            lower[k] = max(lower[k],(num+den-1)//den)
    return lower


def floor_root(x,e):
    """Largest integer whose positive e-th power is at most x."""
    a,b = 0,1<<((x.bit_length()+e-1)//e)
    while b-a>1:
        c = (a+b)//2
        if c**e<=x:
            a = c
        else:
            b = c
    assert a**e<=x<(a+1)**e
    return a


def degree_product(graph):
    """Sah-Sawhney-Stoner-Zhao, Thm 1.4. Round roots down before multiplying."""
    scale = 2*max(1,len(graph))
    num = den = 1
    for d,m in Counter(map(len,graph.values())).items():
        num *= floor_root(pow(scale,d+1)*pow(d+2,m),d+1)
        den *= scale
    return (num+den-1)//den


def guaranteed_words(n,rows,*,irregular=True):
    """Bound the number of distinct legal words at both constants."""
    if n<3 or not rows or any(not 1<=abs(x)<=n for row in rows for x in row):
        raise ValueError("need mixed triples on the stated names")
    graphs = move_graphs(n,rows)
    a,b = (ordered_sizes(g) for g in graphs)
    # Bucket by total ones. The two certificates in one bucket can overlap.
    by_weight = sum(max(a[k] if k<len(a) else 0, b[n-k] if n-k<len(b) else 0)
                    for k in range(n+1))
    assert by_weight>=2+sum(map(len,graphs))
    count = by_weight
    if irregular:
        # A nonempty input leaves an initial true literal in each clause.
        # No independent move set reaches the other constant.
        count = max(count,1+max(map(degree_product,graphs)))
    assert count<=1<<n
    return count


def bounded_coin(n,bound):
    if not 2<=bound<=1<<n:
        raise ValueError("invalid number of certified words")
    bits = n+4
    scale = 1<<bits
    lo = Fraction(bound,1+bound)
    hi = Fraction(1<<n,(1<<n)+1)
    a = int((lo+hi)*(scale//2))
    p = Fraction(a,scale)
    error = max(hi-p,p-lo)+Fraction(1,scale)
    assert error<Fraction(1,2*(bound+1))
    return PairCoin(a,bits,error)


class DeficitPair(ConflictPair):
    """Same signed input and draw() as ConflictPair, no new metadata."""

    def __init__(self,rec,*,irregular=True):
        super().__init__(rec)
        self.prior = self.coin
        k = max(map(len,self.cubes))
        n = self.g.n
        self.bound = max((1<<k)+int(k<n),
                         guaranteed_words(n,self.g.clauses,irregular=irregular))
        self.coin = bounded_coin(n,self.bound)
        assert self.coin.error<=self.prior.error
