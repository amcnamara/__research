"""Measure a projected sign by replay on arbitrary dummy words.

The pilot has a deliberately small positive controller which recovers
by trial on the six old clauses. The extraction below gets its seed
width and arbitrary evaluations. It gets no matrix or solution from it.
"""
from fractions import Fraction
from random import Random

from decoding_chart_sketches import vector_sum
from decoding_two_public_words_from_an_affine_space_of_odd_moments import basis, recover
from recovering_a_witness_from_an_unsigned_public_duration import gl, ok, support
from separating_two_public_words_by_one_affine_response import Row
from two_public_words_after_signed_odd_power_gates import Print


def syndrome(rows,x):
    return vector_sum(rows[i] for i in support(x))


def inverse(rows):
    linear={}
    null=[]
    for i,v in enumerate(rows):
        u=1<<i
        while v:
            j=v.bit_length()-1
            if j not in linear:
                linear[j]=(v,u)
                break
            t,w=linear[j]
            v ^= t
            u ^= w
        if not v:
            null.append(u)

    def lift(s):
        x=0
        while s:
            j=s.bit_length()-1
            if j not in linear:
                return None
            t,u=linear[j]
            s ^= t
            x ^= u
        return x
    return lift,null


def random_plane(N,kernel,rng):
    """Rows give the seed response to each unit vector of the print."""
    E=basis(kernel)
    d=N-len(E)
    free=[i for i in range(N) if i not in E]
    rows=[0]*N
    for i in free:
        rows[i]=rng.getrandbits(d)
    if len(basis(rows))<d:
        for j,i in enumerate(free):
            rows[i]=1<<j
    for i in sorted(E):
        rows[i]=syndrome(rows,E[i])
    assert len(basis(rows))==d and not any(syndrome(rows,w) for w in kernel)
    return rows


class Pilot:
    def __init__(self,P,rng):
        # Only on this fixed small class can the controller afford all
        # eight lifts. The four difference classes use the same shift.
        assert P.n==3
        potential=[P.lift(x) for x in range(8)]
        live=[w for w in potential if ok(P.rows,w)]
        x,y=live
        diffs=[potential[z]^potential[z^2] for z in (0,1,4,5)]
        if x^y==diffs[-1]:
            diffs.reverse()
        kernel=[diffs[0]^v for v in diffs[1:3]]
        # The intermediate bits need not have affine sums, so only
        # the chosen input pairs from the spanning triple are used.
        assert x^y in diffs[:3]
        self.d=P.N-2
        self.checks=random_plane(P.N,kernel,rng)
        self.target=syndrome(self.checks,x^y)
        assert self.target>=16
        changed=list(support(x^y))
        chosen=(changed+changed)[:16]
        rest=[i for i in range(P.N) if i not in chosen]
        assert len(chosen)==16
        self.groups=[]
        for a,b in zip(chosen,rest):
            mask=(1<<a)|(1<<b)
            self.groups.append((mask,mask&x))
        self.count=0

    def answer(self,u,z):
        self.count+=1
        mask,v=self.groups[u&15]
        sign=(self.target&u).bit_count()&1
        return ((syndrome(self.checks,z)&u).bit_count()&1)^(
            (1^sign)*int(z&mask==v))

    def check(self,P):
        x,y=[P.lift(z) for z in range(8) if ok(P.rows,P.lift(z))]
        high=self.target&-16
        pivot=high&-high
        # All selector and phase settings. Every other seed bit
        # contributes a common shift to the two uncorrected answers.
        for i in range(16):
            for u in (i,i^pivot):
                assert self.answer(u,x)^self.answer(u,y)
        return x,y


def slopes(answer,N,d,rng,samples):
    """Each queried assignment lies in {0,e_1,...,e_N}."""
    rows=[0]*N
    votes=[]
    def units(u):
        b=answer(u,0)
        return [answer(u,1<<j)^b for j in range(N)]
    for i in range(d):
        counts=[0]*N
        for _ in range(samples):
            v=rng.getrandbits(d)
            for j,(a,b) in enumerate(zip(units(v),units(v^(1<<i)))):
                counts[j]+=a^b
        for j,k in enumerate(counts):
            rows[j]|=int(2*k>samples)<<i
            votes.append(min(k,samples-k))
    return rows,max(votes)


def trial(P,answer,d,rng):
    rows,worst=slopes(answer,P.N,d,rng,97)
    lift,null=inverse(rows)
    directions=list(basis(P.pack(v) for v in null).values())
    if len(directions)>=P.t:
        return None
    for attempt in range(1,5):
        x,y=rng.getrandbits(P.N),rng.getrandbits(P.N)
        xy=syndrome(rows,x^y)
        def pulse(u):
            return 1-2*(answer(u,x)^answer(u,y)^((xy&u).bit_count()&1))
        modes=gl(Row(d),pulse,Fraction(1,4),rng)
        for j,s in enumerate(sorted(modes),1):
            v=lift(s)
            if v is None:
                continue
            pairs=recover(P.f,P.t,P.pack(v),directions)
            for a,b in pairs:
                if max(a,b)>=1<<P.n:
                    continue
                u,w=P.lift(a),P.lift(b)
                if syndrome(rows,u^w)==s and ok(P.rows,u) and ok(P.rows,w):
                    return (u,w),rows,s,(worst,attempt,len(modes),j,len(pairs),len(directions)),(a,b)
    return None


def main():
    for sel in (0,1,4,5):
        raw=[tuple(-i if w>>(i-1)&1 else i for i in range(1,4))
             for w in range(8) if w not in (sel,sel^2)]
        rng=Random(8700+sel)
        P=Print(3,raw,3,rng)
        ctrl=Pilot(P,rng)
        result=trial(P,ctrl.answer,ctrl.d,rng)
        calls=ctrl.count
        assert result is not None
        words,rows,s,statistics,source=result
        assert rows==ctrl.checks and s==ctrl.target
        assert words==ctrl.check(P) and source==(sel,sel^2)
        # All positions are signed and permuted. Include zero as an endpoint.
        print("signed",source,P.N,len(P.rows),ctrl.d,calls,statistics,
              "first signed address",P.col[1],flush=True)


if __name__=="__main__":
    main()
