"""Read complete numbered formulas, recover tables, and score every returned original witness."""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from random import Random

from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from estimating_fourier_agreement_from_paired_signed_star_queries import heavy_cosets
from listing_two_phase_words_with_conditional_walsh_queries import ConditionalPhaseLists
from quantum_source_fingerprint import fwht
from received_two_phase_sat_shift_formulas import ReceivedShiftFormula,make_formula,permutation,reference


def permuted(clauses,seed):
    rng=Random(seed)
    rows=[tuple(rng.sample(c,len(c))) for c in clauses]
    rng.shuffle(rows)
    return rows


def raw_digest(clauses):
    return sha256("".join(" ".join(map(str,c))+" 0\n" for c in clauses).encode()).hexdigest()


def literal_check(clauses,values):
    return sum(all(values[abs(x)]==int(x<0) for x in c) for c in clauses)


def old_probe(read):
    m=read.width
    def inverse_at(u):
        off=read.second_bit(u,0)
        return sum((read.second_bit(u,1<<i)^off)<<i for i in range(m))
    off=read.first_bit(0,0)
    slope=sum((off^read.first_bit(1<<i,0))<<i for i in range(m))
    b=inverse_at(slope)
    a=sum(read.first_bit(0,inverse_at(1<<i)^b)<<i for i in range(m))
    return a,b


def reference_candidates(read):
    """The direct structural incumbent uses four candidate low patterns on the marked source."""
    m=read.width
    if read.mode=="dense":
        off=read.first_bit(0,0)
        a=sum((read.first_bit(1<<(i^1),0)^off)<<i for i in range(m))
        b=sum((read.first_bit(0,1<<(i^1))^off)<<i for i in range(m))
        return {(a,b)}
    _,b0=old_probe(read)
    lows=range(4) if read.mode=="marked" else (b0&3,)
    result=set()
    for low in lows:
        b=(b0&~3)|low
        a=sum(read.first_bit(0,permutation(1<<i,m,inverse=True)^b)<<i for i in range(m))
        result.add((a,b))
    return result


def overlap_candidates(read,delta,rng):
    """Use actual pairwise pre-final products in the previously published prefix estimator."""
    m=read.width
    bound=Fraction(3,2) if read.mode=="marked" else Fraction(1)
    mask=(1<<m)-1
    calls=0
    @lru_cache(maxsize=8192)
    def scaled(z):
        value=read.last_scaled(z>>m,z&mask)
        return max(-bound,min(bound,value))
    def pair(shift,random):
        nonlocal calls
        calls+=1
        z=random.getrandbits(2*m)
        return float(scaled(z)*scaled(z^shift)/bound**2)
    labels=heavy_cosets([1<<i for i in range(2*m)],float((delta/bound)**2),1/32,pair,rng)
    return {(s>>m,s&mask) for s in labels},calls,scaled.cache_info().misses


def evaluated(read,candidates):
    results={}
    for pair in sorted(candidates):
        cost,values=read.complete(pair)
        assert len(values)==read.gates.last+1 and cost==literal_check(read.clauses,values)
        results[pair]=cost
    return results


def run_case(width,mode,a,b,corrupt,seed,*,compare_overlap=True):
    raw=permuted(make_formula(width,mode,a,b,corrupt=corrupt),seed)
    read=ReceivedShiftFormula(raw)
    size=1<<width
    # Everything downstream of the reader receives only the decoded raw formula.
    incumbent=evaluated(read,reference_candidates(read))
    delta=Fraction(3,4)
    local_scores={}
    if mode!="dense":
        reader=ConditionalPhaseLists(width,read.first_bit,read.second_bit,
                                    sparse_rows=read.sparse_row,l1_bounds=(2,2))
        local_scores=evaluated(read,reader.candidates(delta,Random(30199)))
    pair_scores={}
    if compare_overlap:
        pairs,calls,addresses=overlap_candidates(read,delta,Random(6731))
        pair_scores=evaluated(read,pairs)
    else:
        calls=addresses=0
    passing={(a,b)} if not corrupt else set()
    def accepted(scores):
        return {word for word,cost in scores.items() if cost==0}
    assert accepted(incumbent)==passing
    if mode!="dense":
        assert accepted(local_scores)==passing
    if compare_overlap:
        assert accepted(pair_scores)==passing
    good,pure=None,None
    if width<=6:
        g=[[1-2*read.first_bit(x,y) for x in range(size)] for y in range(size)]
        d=[[1-2*read.second_bit(u,v) for v in range(size)] for u in range(size)]
        assert all(g[y][x]==1-2*reference(mode,x^a,y^b,width)
                   for x in range(size) for y in range(size))
        direct=full_gate_amplitudes(g,d)
        before=fwht(g[y][x] for x in range(size) for y in range(size))
        for z,w in enumerate(before):
            if not corrupt:
                assert read.last_scaled(z>>width,z%(1<<width))==Fraction(w*d[z>>width][z%size],size)
        one=[Fraction(w,size**2) for w in before]
        one_d=[Fraction(w,size**2) for w in fwht(d[u][v] for u in range(size) for v in range(size))]
        kind=Fraction(13,16) if mode=="marked" else Fraction(1)
        assert direct[a,b]==kind
        if mode=="dense":
            assert all(len({abs(v) for v in fwht(row)})==1 for row in g+d)
        assert max(map(abs,one+one_d))<=(Fraction(3,2) if mode=="marked" else 1)/size
        good={}
        for word,amplitude in direct.items():
            if amplitude:
                score,values=read.complete(word)
                assert score==literal_check(raw,values)
                if not score:
                    good[word]=amplitude**2
        assert good==({(a,b):kind**2} if not corrupt else {})
        if mode!="dense":
            pure_pair=old_probe(read)
            pure=evaluated(read,[pure_pair])[pure_pair]
    original,values=read.complete((a,b))
    assert original==int(corrupt)
    if not corrupt:
        damaged=values.copy()
        damaged[2*width+1]^=1
        assert literal_check(raw,damaged)>0
    print("received",mode,width,corrupt,len(raw),read.gates.last,raw_digest(raw),
          "zero words",len(accepted(incumbent)),"ideal old-probe cost",pure,
          "two-phase mass",good,"sparse/structural/overlap list costs",
          sorted(local_scores.values()),sorted(incumbent.values()),sorted(pair_scores.values()),
          "sampled overlap pairs and distinct scaled-address evaluations",calls,addresses,flush=True)


def sampled_conditional_return():
    """Exercise the outer randomized prefix reader past its direct-transform budget."""
    width=14
    planted=(9929,13091)
    raw=permuted(make_formula(width,"exact",*planted),9017)
    read=ReceivedShiftFormula(raw)
    reader=ConditionalPhaseLists(read.width,read.first_bit,read.second_bit,
                                 sparse_rows=read.sparse_row,l1_bounds=(1,1))
    candidates=reader.candidates(Fraction(7,8),Random(94873))
    scores=evaluated(read,candidates)
    assert scores=={planted:0} and evaluated(read,reference_candidates(read))==scores
    addresses={index for (first,index) in reader.cached if not first}
    assert 0<len(addresses)<1<<width
    assert reader.reads["effective addresses"]!=1<<width
    print("sampled conditional prefix return",width,len(raw),read.gates.last,raw_digest(raw),
          "effective calls",reader.reads["effective addresses"],"distinct second rows",len(addresses),
          "full-word losses",list(scores.values()),flush=True)


if __name__=="__main__":
    for mode,width in (("exact",5),("marked",5),("dense",6)):
        for damaged in (False,True):
            run_case(width,mode,13,23,damaged,40287+damaged)
    run_case(10,"marked",789,855,False,6346,compare_overlap=False)
    sampled_conditional_return()
