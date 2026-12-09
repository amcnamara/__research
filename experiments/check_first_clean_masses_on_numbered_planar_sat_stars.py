"""Disjoint old-word classes, microscopic multiplicities, and the actual two-arm restart law."""

import json
from argparse import ArgumentParser
from base64 import b64decode, b64encode
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import checksum, literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_original_vertex_additions_on_two_error_planar_sat_frames import cubic_ladder
from contracting_clean_phases_in_buffered_planar_sat import NumberedContractedSAT
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


@cache
def original_interior(field, s, t):
    """Read the actual twelve-vertex edge substitution; enumerate its complete integer spectrum."""
    physical,_=triangle_rich_cubic(nx.MultiGraph([(0,1)]*3))
    inside=set(range(2,14))
    edges=[(a,b) for a,b in physical.edges if a in inside and b in inside]
    attachments=[(a,b) for a,b in physical.edges if a in (0,1) and b in inside]
    assert len(edges)==17 and set(attachments)=={(0,2),(1,3)}
    masks=[(1 << (a-2)) | (1 << (b-2)) for a,b in edges]
    costs=[]
    for x in range(4096):
        occupied=sum(x&pair==pair for pair in masks)
        costs.append(-x.bit_count()-4*(x&field).bit_count()+2*(occupied+s*(x&1)+t*((x>>1)&1)))
    floor=min(costs)
    return Counter(costs),tuple(i for i,v in enumerate(costs) if v==floor)


def local_data(law,old):
    data=[]
    for i,(u,v) in enumerate(law.ends):
        field=(law.field>>(law.n+12*i))&4095
        data.append(original_interior(field,(old>>u)&1,(old>>v)&1))
    return data


def energy_histogram(law):
    complete=Counter()
    old_ground={}
    for old in range(1<<law.n):
        unary=-old.bit_count()-4*(old&law.field).bit_count()
        hist=Counter({unary:1})
        for i,(levels,patterns) in enumerate(local_data(law,old)):
            u,v=law.ends[i]
            pair=2*((old>>u)&1)+((old>>v)&1)
            assert (min(levels),len(patterns))==law.local[i][pair]
            updated=Counter()
            for e,a in hist.items():
                for cost,b in levels.items():
                    updated[e+cost]+=a*b
            hist=updated
        smallest=min(hist)
        old_ground[old]=(smallest,hist[smallest])
        complete.update(hist)
    floor=min(complete)
    assert sum(complete.values())==1<<law.N and floor==law.floor
    return old_ground, Counter({e-floor:m for e,m in complete.items()})


def chart_choices(law,chart,old):
    """Product of the actual exact branch probabilities for a specified old word."""
    phase={}
    for v,label in enumerate(chart.labels):
        bit=((old^law.shore)>>v)&1
        if phase.setdefault(label,bit)!=bit:
            return Fraction(),[]
    mass=Fraction(1)
    calls=[]
    for v,neighbors,choices in reversed(chart.steps):
        state=sum(phase[j]<<i for i,j in enumerate(neighbors))
        z,o=choices[state]
        value=phase[v]
        mass *= Fraction((z,o)[value],z+o)
        calls.append((z+o,z if value else 0))
    return mass,calls


def is_clean(old,group):
    return all(((old>>u)^(old>>v))&1 for u,v in group)


def disjoint_counts(law,old_ground):
    first=[0]*len(law.groups)
    measure=Counter()
    proposals=Counter()
    starts={}
    cursor=0
    for chart in law.best:
        starts[chart.labels]=cursor
        cursor+=chart.count
    assert cursor==law.ground_envelope
    for group, chart in zip(law.groups,law.charts,strict=True):
        feasible = {x:(e,m) for x,(e,m) in old_ground.items() if is_clean(x,group)}
        floor = min(e for e,_ in feasible.values())
        total = sum(m for e,m in feasible.values() if e==floor)
        assert (floor,total)==(chart.floor,chart.count)
        for old,(energy,count) in old_ground.items():
            expected = Fraction(count,total) if old in feasible and energy==floor else 0
            assert chart_choices(law,chart,old)[0]==expected
    grounds = {x:m for x,(e,m) in old_ground.items() if e==law.floor}
    for old,m in grounds.items():
        clean=[i for i,group in enumerate(law.groups) if is_clean(old,group)]
        assert len(clean)==law.coverage(old)>0
        first[clean[0]]+=m
        for i,chart in enumerate(law.charts):
            prob,_=chart_choices(law,chart,old)
            if i in clean:
                assert chart.floor==law.floor and prob==Fraction(m,chart.count)
                proposals[old]+=Fraction(chart.count,cursor)*prob
                measure[old]+=Fraction(chart.count,cursor)*prob/len(clean)
            else:
                assert prob==0
        assert measure[old]==Fraction(m,cursor)
    g=sum(grounds.values())
    assert sum(first)==law.g==g and sum(measure.values())==Fraction(g,cursor)
    uncorrected=sum(abs(proposals[x]-Fraction(m,g)) for x,m in grounds.items())/2
    return grounds,first,uncorrected,starts


def normalized(law,grounds,levels):
    q=law.q
    g=sum(grounds.values())
    cap=1<<law.N
    L=law.ground_envelope
    Z=sum(m*q**j for j,m in levels.items())
    S=L+cap*q
    p0=Fraction(L,1)/S
    # Explicit probability of each energy class on one attempt of the real program.
    single={0:p0*Fraction(g,L)}
    for j,m in levels.items():
        if j:
            single[j]=(1-p0)*Fraction(m,cap)*q**(j-1)
    accept=sum(single.values())
    assert accept==Z/S
    assert all(single[j]/accept==m*q**j/Z for j,m in levels.items())
    # Retaining the initially sampled arm after each rejection gives ground mass p0.
    wrong=abs(p0-g/Z)
    assert wrong>0
    return Z,1/accept,wrong


def concrete_ground(law,old):
    return old | sum(patterns[0] << (law.n+12*i)
                     for i,(_,patterns) in enumerate(local_data(law,old)))


class Tape:
    def __init__(self,operations):
        self.operations=iter(operations)
        self.log=[]

    def take(self,kind,bound):
        expected,upper,value=next(self.operations)
        assert (expected,upper)==(kind,bound)
        assert 0<=value<(1<<bound if kind=="bits" else bound)
        self.log.append((kind,bound))
        return value

    def randrange(self,upper):
        return self.take("range",upper)

    def getrandbits(self,size):
        return self.take("bits",size)

    def choice(self,options):
        return options[self.take("choice",len(options))]

    def exhausted(self):
        assert next(self.operations,None) is None


def crossed_tape(law,grounds,starts):
    """Reject in the chart arm, reject twice in the uniform arm, then return an actual tail."""
    old=next(x for x in sorted(grounds) if law.coverage(x)>1)
    chart=next(c for c in law.best if chart_choices(law,c,old)[0]>0)
    _,path=chart_choices(law,chart,old)
    ground=concrete_ground(law,old)
    n=law.N
    assert law.energy(ground)==law.floor
    higher=sorted((law.energy(ground^(1<<i))-law.floor,ground^(1<<i)) for i in range(n))
    gap,tail=next((gap,x) for gap,x in higher if gap>=2)
    a,b=law.q.numerator,law.q.denominator
    L=law.ground_envelope
    total=b*L+(1<<n)*a
    arm=("range",total,b*L)
    num,den=a**(gap-1),b**(gap-1)
    operations=[("range",total,0),("range",L,starts[chart.labels])]
    operations.extend(("range",bound,value) for bound,value in path)
    operations.extend((("range",law.coverage(old),1),arm,("bits",n,ground),arm,("bits",n,tail),
                       ("range",den,num),arm,("bits",n,tail),("range",den,num-1)))
    rng=Tape(operations)
    assert law.logical_draw(rng)==tail
    rng.exhausted()
    assert sum(op==("range",total) for op in rng.log)==4
    assert den.bit_length() <= max(1,(gap-1)*b.bit_length())
    operations=[arm,("bits",n,ground),("range",total,0),("range",L,starts[chart.labels])]
    operations.extend(("range",bound,value) for bound,value in path)
    operations.append(("range",law.coverage(old),0))
    operations.extend(("choice",len(patterns),0) for _,patterns in local_data(law,old))
    rng=Tape(operations)
    assert law.logical_draw(rng)==ground
    rng.exhausted()
    assert sum(op==("range",total) for op in rng.log)==2
    return tail,gap,total.bit_length(),den.bit_length()


def test_law(law):
    old_ground,hist=energy_histogram(law)
    grounds,first,uncorrected,starts=disjoint_counts(law,old_ground)
    Z,wait,wrong=normalized(law,grounds,hist)
    assert sorted(grounds.values())==[118098,118098,157464]
    assert sorted(law.coverage(x) for x in grounds)==[4,5,5]
    assert uncorrected==Fraction(6,115)
    assert any(law.ends[i]==law.ends[j] and law.local[i]!=law.local[j]
               for i,j in combinations(range(len(law.ends)),2))
    assert 7396098 < 10**7*wrong < 7396099
    wait_floor=wait.numerator.bit_length()-wait.denominator.bit_length()
    if wait < (1<<wait_floor):
        wait_floor-=1
    assert (1<<wait_floor) <= wait < (1<<(wait_floor+1))
    assert law.q==grid_weight(COLD_CELL)
    registered=law.q**(2*law.N+31)
    uniform_envelope=(1<<law.N)*registered
    registered_low=law.ground_envelope/(law.g+uniform_envelope)
    registered_high=(law.ground_envelope+uniform_envelope)/law.g
    assert Fraction(4599999,10**6) < registered_low <= registered_high < Fraction(4600001,10**6)
    tail,gap,arm_bits,accept_bits=crossed_tape(law,grounds,starts)
    return tail,(law.floor,law.g,law.ground_envelope,first,uncorrected,len(hist),hist[1],
                 float(law.g/Z),float(wrong),wait_floor,
                 gap,arm_bits,accept_bits)


class FixedErrors:
    def __init__(self,errors,seed):
        self.errors=iter(errors)
        self.entropy=Random(seed)

    def getrandbits(self,n):
        return self.entropy.getrandbits(n)

    def randrange(self,upper):
        assert upper==7
        return 0 if next(self.errors) else 6


def paired_gauges(reader):
    base=reader.condition(0)
    N=len(base.nodes)
    t=Fraction(2,7)
    masses=[comb(N,k)*t**k*(1-t)**(N-k) for k in range(N+1)]
    assert sum(masses)==1 and sum(k*p for k,p in enumerate(masses))==N*t
    assert sum(p*3**min(k,N-k) for k,p in enumerate(masses)) <= (1-t+3*t)**N
    for number in (0,3,N//2,N-2,N):
        errors=[j<number for j in range(N)]
        outputs=[]
        for o in (0,1):
            frame,k=base.balanced_frame(t,FixedErrors(errors,88731),orientation=o)
            assert k==number
            conditioned=reader.condition(frame)
            assert conditioned.field.bit_count()==min(k,N-k)
            for i,v in enumerate(base.nodes):
                for pin in base.triangles[v]:
                    observed=(frame&base.bundles[pin]).bit_count()&1
                    assert observed==int(errors[i])^o^base.base_gauge[pin]
            outputs.append((frame,conditioned.field))
        assert (outputs[0][0]^outputs[1][0]).bit_count()==3*N
        if 2*number==N:
            assert outputs[0][1]^outputs[1][1]==(1<<N)-1
        else:
            assert outputs[0][1]==outputs[1][1]
    return 10


BARE_WORD=Path(__file__).with_name("first_clean_planar_nonground_bare.json")


def retained_word(filename,write,physical,printed,input_digest,pins):
    names=len(physical)
    assert set(physical)==set(range(1,names+1))
    if write:
        bits=bytearray((names+7)//8)
        for site,bit in physical.items():
            bits[(site-1)//8]|=bit<<((site-1)%8)
        record={"input_sha256_int32_le":input_digest,"first_name":1,"name_count":names,
                "bit_order":"LSB first, ascending original name","bits_base64":b64encode(bits).decode("ascii")}
        filename.write_text(json.dumps(record,indent=2)+"\n")
    record=json.loads(filename.read_text())
    assert record["input_sha256_int32_le"]==input_digest
    assert (record["first_name"],record["name_count"])==(1,names)
    assert record["bit_order"]=="LSB first, ascending original name"
    bits=b64decode(record["bits_base64"],validate=True)
    assert len(bits)==(names+7)//8 and not (names%8 and bits[-1]>>(names%8))
    saved={i+1:(bits[i//8]>>(i%8))&1 for i in range(names)}
    assert saved==physical and all(saved[v]==b for v,b in pins.items())
    return sha256(bits).hexdigest(),literal_loss(printed,saved,set(range(1,names+1)))


def run_native(decorated,save_bare=None):
    graph,_=cubic_ladder(3)
    rich,_=triangle_rich_cubic(graph)
    case=independent_set_print(rich,decorated,repeats=1,seed=80357+decorated)
    reader=NumberedContractedSAT(case.native.printed)
    source_frame=case.frame(161,Random(6391))
    pins=physical_pins(case,source_frame)
    ref=reader.condition(reader.read_pins(pins))
    law=ref.spins
    tail,stats=test_law(law)
    named=ref.lift(law.parities(tail),Random(88666))
    loss,physical=reader.native.complete(named)
    assert case.from_physical(physical)==named and all(physical[v]==b for v,b in pins.items())
    observed={abs(v) for clause in reader.native.printed for v in clause}
    assert loss==literal_loss(reader.native.printed,physical,observed)
    decoded=case.from_physical(physical)
    spin=sum((((decoded&ref.bundles[v]).bit_count()&1)^law.offsets[v])<<i
             for i,v in enumerate(law.nodes))
    assert spin==tail and law.energy(spin)-law.floor==3
    digest=sha256(bytes(physical[i] for i in sorted(physical))).hexdigest()
    expect=("85e7ca73d7164657084353dd210c2e8c0a0410af4ac5613ea8e521dbab8b34e5",
            "a9715a643ede6ecff52f63b5859abbe3589d13e4248fd93ad569c68aef82c523")
    assert digest==expect[decorated] and loss==(2054,2135)[decorated]
    input_digest=checksum(reader.native.printed)
    if not decorated:
        packed,stored_loss=retained_word(save_bare or BARE_WORD,save_bare is not None,physical,
                                         reader.native.printed,input_digest,pins)
        assert stored_loss==loss
        print("stored bare file, packed bits SHA256",packed,flush=True)
    return stats,len(physical),len(reader.native.printed),loss,input_digest,digest,paired_gauges(reader)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--save-bare",type=Path,help="Write the complete bare witness to this JSON path.")
    options=parser.parse_args()
    for decorated in (False,True):
        print("weighted original, exact classes, physical names/rows/loss/hash, paired frames",
              decorated,run_native(decorated,options.save_bare),flush=True)
