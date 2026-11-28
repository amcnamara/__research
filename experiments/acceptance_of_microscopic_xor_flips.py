"""Full output-flip rejection costs, including positive transfer and exact second moments."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import groupby, product
from math import prod
from random import Random

from check_physical_gate_graph import body_fixture
from check_xor_output_pin_resets import contiguous_fixture
from consistent_xor_expander_cut import group_observations
from interior_selector_marginal import A, W, IDENTITY, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, COLORS, Group
from partial_observations_on_xor_expanders import square_erasures
from physical_xor_parent_law import decode_gate_body
from sampler_cut_mixtures import mgg_edges
from xor_output_pin_resets import PinnedOutputStage


def buffered_square_errors(edges,radius):
    """Return one erroneous edge per selected square. Different squares are farther than radius."""
    if radius<0:
        raise ValueError("the exclusion radius must be nonnegative")
    squares=square_erasures(edges)
    neighbors=defaultdict(set)
    for u,v in edges.values():
        neighbors[u].add(v)
        neighbors[v].add(u)
    blocked,chosen=set(),{}
    for e,path in squares.items():
        vertices={v for g in (e,*path) for v in edges[g]}
        if blocked & vertices:
            continue
        chosen[e]=path
        ball=set(vertices)
        for _ in range(radius):
            ball.update(set().union(*(neighbors[v] for v in ball)))
        blocked.update(ball)
    return chosen


def right_endpoint_checks():
    tests=paths=0
    for k in range(1,7):
        theta=F(3,W**(k+1)-1)
        right_bound=(1+F(2,W))*(1+theta)
        assert right_bound<F(A+1,A)
        for u,z,shift in product(COLORS,COLORS,BITS):
            spacer=bridge(k,shift)
            masses=[]
            for c in BITS:
                table=private(c)
                masses.append([table[u][v]*spacer[v][z] for v in COLORS])
                if k<=3:
                    for v in COLORS:
                        literal=0
                        for inside in product(COLORS,repeat=k-1):
                            word=(v,*inside,z)
                            literal+=prod(A+int((x-y-int(j==k-1)*shift)%3==0)
                                          for j,(x,y) in enumerate(zip(word,word[1:])))
                        assert 3*literal==spacer[v][z]
                        paths+=1
            q=F(masses[0][u],sum(masses[0]))
            assert F(1,4)<=q<=F(1,2)
            for old,new in ((0,1),(1,0)):
                a,b=masses[old],masses[new]
                ratio=F(sum(b),sum(a))
                assert 1/right_bound<=ratio<=right_bound
                moment=sum(F(y*y*sum(a),x*sum(b)**2) for x,y in zip(a,b))
                denom=(A+q)**2 if old==0 else A*(A+1)
                assert moment==1+q*(1-q)/denom
                assert moment>=1+F(1,8*(A+1)**2)
                tests+=1
    return tests,paths


def packet_changes():
    tests=silent=0
    def_max=net_max=0
    for table in ((0,1,1,0),(1,0,0,1)):
        for h in product(BITS,repeat=2):
            group=Group("copy",tuple(range(5)),(),h,table)
            for tau in product(BITS,repeat=5):
                for word in product(BITS,repeat=5):
                    old=group.controls(tau,word)
                    new=group.controls(tau,(1-word[0],*word[1:]))
                    changed=sum(x!=y for x,y in zip(old,new))
                    net=abs(sum(old)-sum(new))
                    assert changed<=9 and net<=5
                    assert changed == (1-tau[0])+sum(t+2*(1-t)*s for t,s in zip(tau[1:],word[1:]))
                    if not changed:
                        assert tau==(1,0,0,0,0) and not any(word[1:])
                        silent+=1
                    if len(set(tau))==1:
                        assert changed>=(4 if tau[0] else 1)
                    tests+=1
                    def_max=max(def_max,changed)
                    net_max=max(net_max,net)
    assert def_max==9 and net_max==5
    # Rational certificates for the logarithmic sandwich, with a>96.
    assert 9*F(1,342)-5*F(1,2559)-F(18,100*96)>F(1,45)
    assert 9*F(1,341)+5*F(1,2559)+F(18,100*96)<F(1,32)
    return tests,silent


def packing_checks():
    rng=Random(69813)
    masks=selected=0
    for side in (2,3,6,7,11,17,31):
        raw=mgg_edges(side)
        rng.shuffle(raw)
        edges=dict(enumerate(raw))
        neighbors=defaultdict(set)
        for u,v in raw:
            neighbors[u].add(v)
            neighbors[v].add(u)
        for radius in (0,1,2,3):
            errors=buffered_square_errors(edges,radius)
            prior=set()
            for e,path in errors.items():
                vertices={v for g in (e,*path) for v in edges[g]}
                ball=set(vertices)
                for _ in range(radius):
                    ball.update(set().union(*(neighbors[v] for v in ball)))
                assert not ball & prior
                prior.update(vertices)
                assert sum(g in errors for g in (e,*path))==1
            if side>=6:
                ball_size=1+8*(7**radius-1)//6
                assert 128*ball_size*len(errors)>=side**2
            if side<=3:
                best=min(sum(h[u]^h[v]^(e in errors) for e,(u,v) in edges.items())
                         for h in product(BITS,repeat=side**2))
                assert best==len(errors)
            masks+=1
            selected+=len(errors)
    return masks,selected


def microscopic_second(old,new,changed):
    """Sum Wnew^2/Wold by integer positive transfer, then divide by its common denominator."""
    ring=old.base
    common=A*(A+1)
    runs=[(g,[(s,j==ring.demand_after) for j,(_,s) in items])
          for g,items in groupby(enumerate(ring.letters),key=lambda x:x[1][0])]
    assert len(runs)==len(ring.groups)

    @cache
    def step(a,b,probe,demand):
        before=private(a,probe)
        after=private(b,probe)
        # The fields are the same, so the Boolean table denominator divides the common multiple.
        square=[]
        for u in COLORS:
            field=1 if probe or u==0 else 2
            square.append([after[u][v]**2*(common//(before[u][v]//field))//field for v in COLORS])
        return mul(square,[[z//3 for z in row] for row in bridge(ring.spacer,demand)])

    @cache
    def block(probe,words,positions):
        total=[[0]*3 for _ in COLORS]
        for before,after in words:
            value=IDENTITY
            for s,demand in positions:
                value=mul(value,step(before[s],after[s],probe,demand))
            for u,v in product(COLORS,repeat=2):
                total[u][v]+=value[u][v]
        return total

    answer=0
    for h in product(BITS,repeat=old.count):
        for tau in product(BITS,repeat=ring.n):
            chain=[]
            for g,positions in runs:
                a,b=old.parent_group(g,h),new.parent_group(g,h)
                words=[]
                for w in a.words:
                    flipped=(1-w[0],*w[1:]) if g in changed else w
                    assert flipped in b.words
                    words.append((tuple(a.controls(tau,w)),tuple(b.controls(tau,flipped))))
                chain.append(block(a.kind=="probe",tuple(words),tuple(positions)))
            answer+=trace_chain(chain)
    return F(answer,common**len(ring.letters))


def exact_means():
    tests=seconds=0
    for copies in (2,3,4,6):
        source=contiguous_fixture(copies)
        gs=[i for i,g in enumerate(source.base.groups) if g.kind=="copy"]
        base={g:0 for g in gs}
        reference=PinnedOutputStage(source,base)
        z0=reference.exact_count()
        a=len(source.base.positions[gs[0]])//21
        for d in range(1,copies//2+1):
            wrong=set(gs[:d])
            target=PinnedOutputStage(source,{g:int(g in wrong) for g in gs})
            zy=target.exact_count()
            mean=F(zy,z0)
            big=F(A+1,A)**(9*a*d)
            lam=source.base.penalty
            rho=1+source.base.kappa
            coarse=lam**(-5*d)*rho**(18*a*d)
            assert 1/coarse<=mean<=coarse
            theta=F(3,W**(source.base.spacer+1)-1)
            partial=((1+F(2,W))*(1+theta))**(9*a*d)
            assert 1/partial<=mean<=partial<big
            assert 0<mean/big<1
            if copies<=4:
                chi=F(z0,zy**2)*microscopic_second(reference,target,wrong)
                assert (1+F(1,8*(A+1)**2))**(a*d)<=chi<=big/mean
                seconds+=1
            tests+=1
    return tests,seconds


def dispersed_boolean_comparisons():
    rng=Random(974)
    edges=mgg_edges(2)
    rows,outputs,_=body_fixture(4,edges,None,1,1,92)
    body=decode_gate_body(rows,2,len(rows)//2,demand_step=0)
    pinned=group_observations(body,dict.fromkeys(outputs,0))
    stage=body.stage
    ring=stage.base
    target=set(rng.sample(sorted(pinned),3))
    steps={(c,probe,demand):mul(private(c,probe),bridge(ring.spacer,demand))
           for c,probe,demand in product(BITS,repeat=3)}
    count=0
    for _ in range(20):
        h=tuple(rng.randrange(2) for _ in range(stage.count))
        tau=tuple(rng.randrange(2) for _ in range(ring.n))
        words=[rng.choice(g.words) for g in ring.groups]
        for g in pinned:
            words[g]=(0,*words[g][1:])
        before=[]
        after=[]
        for g,word in enumerate(words):
            group=stage.parent_group(g,h)
            before.append(group.controls(tau,word))
            after.append(group.controls(tau,(1-word[0],*word[1:]) if g in target else word))
        first=[before[g][s] for g,s in ring.letters]
        second=[after[g][s] for g,s in ring.letters]
        changed=sum(x!=y for x,y in zip(first,second))
        assert changed<=9*len(target)
        masses=[]
        for controls in (first,second):
            masses.append(trace_chain([steps[c,ring.groups[g].kind=="probe",j==ring.demand_after]
                                       for j,(c,(g,s)) in enumerate(zip(controls,ring.letters))]))
        isolated=ring.penalty**(sum(first)-sum(second))
        residual=F(masses[1],masses[0])/isolated
        assert (1+ring.kappa)**(-2*changed) <= residual <= (1+ring.kappa)**(2*changed)
        count+=1
    return count


if __name__=="__main__":
    print("%d directed conditional moments and %d directly enumerated spacer endpoint sums." % right_endpoint_checks(),flush=True)
    print("%d native gate flips, including %d silent mixed-selector cases." % packet_changes(),flush=True)
    print("%d buffered masks and %d certified frustrated squares." % packing_checks(),flush=True)
    print("%d exact physical mean acceptances and %d full microscopic second moments." % exact_means(),flush=True)
    print("%d dispersed Boolean color-sum comparisons." % dispersed_boolean_comparisons())
