"""Sharp native passage when the private vulnerable counts are exchangeable given the physical bank."""

from fractions import Fraction
from functools import cache
from itertools import combinations,combinations_with_replacement
from math import comb

from finite_packing_of_shared_bank_sat_words import budget,restricted
from received_shared_sites_on_three_parallel_sat_cells import mask,weighted_choice
from verified_opposed_sat_bank_price_tables import price_tables


@cache
def placement_rewards(n,reversed_count,a,b,private_parity):
    if n not in (3,6) or not (0<reversed_count<n):
        raise ValueError("the registered comparison uses three or six cells of two types")
    subsets = tuple(combinations(range(n),reversed_count))
    rewards = {}
    for t in combinations_with_replacement(range(private_parity,16,2),n):
        total = sum(min(a,z) for z in t)
        difference = tuple(min(b,z)-min(a,z) for z in t)
        rewards[t] = sum(total+sum(difference[i] for i in s)<=budget(n) for s in subsets)
    return len(subsets),rewards


def verify_private(n,counts,choices,rewards,prices,used):
    if len(prices)!=16 or min(prices)<0:
        raise ValueError("invalid private-count prices")
    if any(sum(prices[z] for z in t)<h for t,h in rewards.items()):
        raise ValueError("an exchangeable private multiset is underpriced")
    use=[Fraction() for _ in counts]
    for t,w in used.items():
        if t not in rewards or w<=0:
            raise ValueError("illegal private count multiset")
        for z in t:
            use[z]+=w
    law=dict(used)
    for z,c in enumerate(counts):
        rest=c-use[z]/n
        if rest<0:
            raise ValueError("private marginal capacity exceeded")
        if rest:
            t=(z,)*n
            law[t]=law.get(t,Fraction())+rest
    upper=Fraction(n,choices)*sum(c*y for c,y in zip(counts,prices,strict=True))
    attained=sum(m*rewards[t] for t,m in law.items())/choices
    if attained!=upper or sum(law.values())!=sum(counts):
        raise ValueError("completed private-count law misses the proposed upper bound")
    return upper,tuple(prices),law


@cache
def private_packing(n,reversed_count,a,b,private_parity,force_exact=False):
    counts=tuple(comb(15,j) if j%2==private_parity else 0 for j in range(16))
    choices,rewards=placement_rewards(n,reversed_count,a,b,private_parity)
    patterns=[t for t,h in rewards.items() if h]
    if not patterns:
        return verify_private(n,counts,choices,rewards,(0,)*16,{})
    exact=force_exact
    while True:
        prices,used=restricted(counts,n,patterns,exact,rewards=[rewards[t] for t in patterns])
        try:
            return verify_private(n,counts,choices,rewards,prices,used)
        except ValueError:
            if exact:
                raise
            exact=True


@cache
def checked_private(n,reversed_count,a,b,parity):
    key=(n,reversed_count,a,b,parity)
    candidate=price_tables()[1].get(key)
    if candidate is None:
        return private_packing(*key)
    counts=tuple(comb(15,j) if j%2==parity else 0 for j in range(16))
    choices,rewards=placement_rewards(*key)
    return verify_private(n,counts,choices,rewards,*candidate)


class ExchangeablePrivateWords:
    def __init__(self,read):
        if len(read.types)!=2 or read.sizes[1]==0:
            raise ValueError("two observed signed types are required")
        reference=(read.types[0][0].bit_count()+read.types[0][1])%2
        if any((d.bit_count()+p)%2!=reference for d,p in read.types):
            raise ValueError("the local private count parities differ on every common physical pattern")
        self.reader=read

    def conditional(self,key):
        a,b=key
        parity=(a+self.reader.types[0][1])%2
        return checked_private(len(self.reader.cells),self.reader.sizes[1],a,b,parity)

    def probability(self):
        return sum(Fraction(m,2**29)*self.conditional(key)[0] for key,m in self.reader.common_counts.items())

    def lift(self,shared,assigned,rng):
        masks=[mask(rng.sample(sites,count)) for sites,count in zip(self.reader.private_sites,assigned,strict=True)]
        return self.reader.write_private(shared,masks)

    def draw(self,rng):
        shared=rng.randrange(1<<15)
        key=tuple((shared^d).bit_count() for d,_ in self.reader.types)
        _,_,law=self.conditional(key)
        counts=list(weighted_choice(law,rng))
        rng.shuffle(counts)
        return self.lift(shared,counts,rng)
