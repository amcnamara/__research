"""Direct cubic obstruction at the 39, 42 and 48 colour choices.

Each test cube varies three printed majority names. All eight points satisfy
the retained clauses and the requested pin. XOR of violation vectors on
the cube is the unit vector for the indicated discarded clause.
"""
from random import Random

from signed_and_rational_pairs_on_the_same_false_triple import core
from forcing_every_surviving_triple_in_the_twisted_colouring import triples
from a_false_colour_with_nonnegative_symmetric_pairs import instance
from check_unconditioned_three_occurrence_native_sources import transformed,literal_score
from rainbow_matchings_in_the_compact_sat_source import printed_rows,buckets
from undoing_public_ports_before_choosing_a_signed_triple import read
from lifting_the_three_colour_trials_to_every_signed_row import force


def tests(C,M,ask=None):
    rare,owner = {},{}
    for i,(core,(r,m)) in enumerate(zip(M.source.cores,M.local)):
        y = core.sites[r.bit_length()-1]
        rare[y] = (i,-1 if m&r else 1)
        for v in core.sites:
            owner[v] = M.triples[i][2]
    z = None if ask is None else owner[abs(ask)]
    if ask is not None:
        assert rare[abs(ask)][1]==(1 if ask>0 else -1)
    D = C if ask is None else force(C,ask)
    selected = {i for i,t in enumerate(M.triples) if t[2]!=z}
    if ask is not None:
        selected.add(rare[abs(ask)][0])
    omitted = {}
    for r in M.source.outside:
        if all(abs(a) in rare for a in r):
            assert len({owner[abs(a)] for a in r})==3
            continue
        v, = {owner[abs(a)] for a in r}
        if v!=z:
            omitted[frozenset(map(abs,r))] = v
    assert len(omitted)==4*(M.q-int(z is not None))
    J = {j for j,row in enumerate(D) if frozenset(map(abs,row)) in omitted}
    assert len(J)==len(omitted)
    by = buckets(M.triples,range(len(M.triples)),2)
    def base(v):
        live = selected-(set(by[v]) if v is not None else set())
        w = M.old_word(live,pay=False)
        return w|{len(w)+1:0,len(w)+2:1}
    # All other colours tripled: the reduced system has a witness but
    # every untouched colour violates each pairwise exclusion.
    W = base(None)
    assert all(any(W[abs(t)]==(t>0) for t in row) for j,row in enumerate(D) if j not in J)
    masks = (0xaa,0xcc,0xf0)
    for i in J:
        scope = tuple(map(abs,D[i]))
        w = base(owner[scope[0]])
        P = {v:255*u for v,u in w.items()}
        P.update(zip(scope,masks))
        for j,row in enumerate(D):
            bad = 255
            for a in row:
                bad &= P[abs(a)]^(255 if a>0 else 0)
            if j not in J:
                assert not bad
            assert bad.bit_count()%2==(i==j)
    return len(J)


def compare(T,seed,expected):
    C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
    M,W = read(C,[])
    assert len(W)==sum(expected)
    keys = [K[3*i+1] for i in range(3)]
    for _,w in W:
        assert not literal_score(C,w)
    assert [sum(w[abs(a)]==(a>0) for _,w in W) for a in keys]==expected
    a = tests(C,M)
    sizes = [tests(C,M,y) for y in keys]
    assert len(set(sizes))==1
    print(len(C),seed,keys,a,sizes,expected,flush=True)


if __name__=='__main__':
    for T,name in [(core(),[6,0,6]),(triples(),[13,0,22]),(instance(),[38,0,26])]:
        for seed in (37,38):
            compare(T,seed,name)
