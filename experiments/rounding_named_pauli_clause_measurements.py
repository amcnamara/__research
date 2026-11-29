"""Round commuting, locally satisfying named Pauli observables to one scored classical SAT word."""

from itertools import combinations

HOGGAR=0x163e5efe76fefe00
FIVE=0x6a59340060519ca2444792e1c7e5bae139daac9fb9fa8635dbe94e715be174539a4c0f561a4227f67b2719b451ac919c0693adca8c9bad2868bd9ef4cab5364625f925b9bae6baa698cc98c89d579d53fd34fc34a561a461d623c623367a267a49b34db360ae64ae649e249ec91989190bb40ba479d579c5d987d986a75ea75e


def symplectic(p,q,width):
    return (((p>>width)&q).bit_count()+((q>>width)&p).bit_count())%2


def y_count(p,width):
    return ((p>>width)&p&((1<<width)-1)).bit_count()


def multiply(p,q,width):
    """P(p) P(q) = i^phase P(p xor q) in the canonical Hermitian section."""
    z_mask=(1<<width)-1
    return (y_count(p,width)+y_count(q,width)-y_count(p^q,width)
            +2*((p&z_mask)&(q>>width)).bit_count())%4


def lines(width):
    for p,q in combinations(range(1,1<<(2*width)),2):
        r=p^q
        if r>q and not symplectic(p,q,width):
            yield p,q,r,multiply(p,q,width)//2


def sign_table(width):
    if width<0 or width>5:
        raise ValueError("supported rounding tables have zero through five qubits")
    if width<3:
        return 0
    if width==3:
        return HOGGAR
    if width==5:
        return FIVE
    return sum(((HOGGAR>>(((p>>5)<<3)|((p&15)>>1)))&1)<<p for p in range(256))


def random_frame(width,rng):
    candidates=list(range(1,1<<(2*width)))
    xs,zs=[],[]
    for _ in range(width):
        x=rng.choice(candidates)
        z=rng.choice([v for v in candidates if symplectic(x,v,width)])
        xs.append(x)
        zs.append(z)
        candidates=[v for v in candidates if not symplectic(x,v,width) and not symplectic(z,v,width)]
    return xs,zs


def lift_frame(p,width,frame):
    xs,zs=frame
    out=0
    phase=y_count(p,width)
    for j,axis in enumerate((*xs,*zs)):
        bit=j+width if j<width else j-width
        if p>>bit&1:
            phase+=multiply(out,axis,width)
            out^=axis
    assert phase%2==0
    return out,(phase//2)%2


def draw_word(operators,width,rng):
    """A single global Clifford relabeling and sign character, shared by all named variables."""
    table=sign_table(width)
    frame=random_frame(width,rng)
    character=rng.randrange(1<<(2*width))
    by_axis={}
    for p,_ in operators.values():
        if p not in by_axis:
            v,sign=lift_frame(p,width,frame)
            by_axis[p]=((table>>v)&1)^sign^((p&character).bit_count()%2)
    return {name:by_axis[p]^sign for name,(p,sign) in operators.items()}


def ordinary_loss(clauses,word):
    return sum(all(word[abs(v)]==int(v<0) for v in row) for row in clauses)
