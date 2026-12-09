"""Compare forward-only, enumerable-fiber and structural readers on the identical raw SAT file."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from random import Random

from check_returned_two_phase_words_on_received_sat_formulas import literal_check, old_probe, permuted, raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from estimating_fourier_agreement_from_paired_signed_star_queries import heavy_cosets
from forward_projected_words_after_two_sat_phase_tables import ForwardProjectedRows, image
from quantum_source_fingerprint import character, fwht
from received_projected_sat_words_on_hidden_and_large_fibers import ReceivedProjectedFormula, projected_formula


class EnumerableFiberReader:
    """Grant a named enumeration of each first-row fiber, and charge building it here."""
    def __init__(self, received):
        self.received=received
        self.n=1<<received.width
        self.p=[]
        self.fibers=defaultdict(list)
        for y in range(self.n):
            sign=1-2*received.first_bit(0,y)
            u=sum((int((1-2*received.first_bit(1<<i,y))!=sign))<<i for i in range(received.width))
            self.p.append(u)
            self.fibers[u].append((y,sign))
        self.proposals=self.samples=0
        self.scaled=lru_cache(maxsize=None)(self._scaled)

    def _scaled(self,z):
        u,v=divmod(z,self.n)
        total=sum(sign*character(v,y) for y,sign in self.fibers.get(u,()))
        return total*(1-2*self.received.second_bit(u,v))

    def sample(self,rng):
        u=self.p[rng.randrange(self.n)]
        f=len(self.fibers[u])
        while True:
            v=rng.randrange(self.n)
            self.proposals+=1
            z=u*self.n+v
            if rng.randrange(f*f)<self.scaled(z)**2:
                self.samples+=1
                return z

    def list(self,rng):
        rec=self.received
        basis=[1<<i for i in range(rec.width)]+[r<<rec.width for r in rec.projection(0)[0]]
        def pair(shift,random):
            z=self.sample(random)
            if random.getrandbits(1):
                z^=shift
            a,b=self.scaled(z),self.scaled(z^shift)
            assert a*a+b*b>0
            return 2*a*b/(a*a+b*b)
        words=heavy_cosets(basis,.45,1/32,pair,rng)
        return {divmod(w,self.n) for w in words}


def actual_law(rec,label):
    n=1<<rec.width
    g=[[1-2*rec.first_bit(x,y) for x in range(n)] for y in range(n)]
    d=[[1-2*rec.second_bit(u,v) for v in range(n)] for u in range(n)]
    quantum=full_gate_amplitudes(g,d)
    rows,_=rec.projection(label[1])
    projected=Counter()
    max_atom=max(v*v for v in quantum.values())
    for (a,b),amplitude in quantum.items():
        projected[image(a,rows),b]+=amplitude**2
    assert sum(projected.values())==1
    assert projected[label]>=Fraction(9,20)
    assert sum(quantum[a,label[1]]!=0 for a in range(n) if image(a,rows)==label[0])>1
    for u in (0,rec.core.tag,rec.core.tag|1):
        actual=fwht(d[u])
        for cut in (Fraction(1,8),Fraction(1,2*n)):
            clipped=rec.clipped_second(u,cut)
            assert all(clipped.get(t,0)==(1 if c>0 else -1)*max(Fraction(abs(c),n)-cut,0)
                       for t,c in enumerate(actual))
    return projected[label],max_atom


def certified(rec, *, ordinary, sample):
    rows=ForwardProjectedRows(rec.width,rec.first_bit,rec.second_bit,
                              clipped_row=None if ordinary else rec.clipped_second)
    # The generic certificate uses lambda<=1/4, L=1 and beta=1/8.
    # On the registered law the clipped label norm is at least 21/32 and each cell <=7/8.
    margin=Fraction(1,8) if ordinary else Fraction(21,32)
    bound=None if ordinary else Fraction(7,8)
    labels=rows.labels(rec.projection,Fraction(9,20),Fraction(1,8),margin,Random(35103),
                       bound=bound,force_prefix=sample)
    costs={}
    for label in labels:
        cost,values=rec.complete(label)
        assert cost==literal_check(rec.clauses,values)
        costs[label]=cost
    print("forward",rec.width,"ordinary",ordinary,"sampled",sample,"costs",costs,
          "calls",dict(rows.reads),"ordinary D bits",rows.tables.reads["second entries"],flush=True)
    return costs


def run(width,a,b,kernel,damaged,seed,*,full):
    clauses=permuted(projected_formula(width,a,b,kernel,corrupt=damaged),seed)
    rec=ReceivedProjectedFormula(clauses)
    target=((a^(a>>rec.half))&rec.half_mask,b)
    costs=certified(rec,ordinary=False,sample=True)
    assert costs.get(target)==int(damaged)
    assert all(v>0 for k,v in costs.items() if k!=target)
    exact,values=rec.complete(target)
    assert exact==literal_check(clauses,values)==int(damaged)
    # The complete older solver still wins on the same incoming rows.
    incumbent=old_probe(rec.core.base)
    _,old=rec.core.complete(incumbent)
    assert incumbent==(a,b) and old==values and literal_check(clauses,old)==int(damaged)
    print("original projected file",width,len(clauses),len(values)-1,raw_digest(clauses),
          "incumbent and lifted costs",literal_check(clauses,old),exact,flush=True)
    if full:
        generic=certified(rec,ordinary=True,sample=False)
        assert generic.get(target)==exact and all(v>0 for k,v in generic.items() if k!=target)
        physical,atom=actual_law(rec,target)
        ct=EnumerableFiberReader(rec)
        enum=ct.list(Random(8575))
        assert target in enum
        for label in enum:
            score,word=rec.complete(label)
            assert score==literal_check(clauses,word) and (label==target or score>0)
        mean=Fraction(sum(len(f)**2 for f in ct.fibers.values()),ct.n)
        assert mean>=Fraction(ct.n,32) and 0<ct.samples<=ct.proposals
        print("exact projected mass and largest full probability",physical,atom,
              "enumerable-fiber input sites, Fourier samples, proposals, exact mean",ct.n,ct.samples,
              ct.proposals,mean,"verified list costs",[rec.complete(z)[0] for z in sorted(enum)],flush=True)
    return clauses,values


if __name__=="__main__":
    a,b=185,154
    rows,word=run(8,a,b,[(-1,)],False,218203,full=True)
    other,fresh=run(8,a,b,[(1,)],False,218203,full=True)
    assert literal_check(rows,fresh)==literal_check(other,word)==2
    run(8,a,b,[(-1,)],True,54371,full=False)
    run(16,42392,51803,[(-1,2),(-3,4,5)],False,615243,full=False)
