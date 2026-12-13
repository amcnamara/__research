"""Check both twelve-block programs, the routed Latin ring and labelled boundaries."""

from itertools import combinations
from random import Random

from linear_positive_triples_on_a_programmable_prism import Split, linear
from shared_color_completions_at_the_prism_marker import SharedColorTable


def small_program(no):
    a = tuple(range(12))
    b = (0,1,2,3,10,11,6,8,4,7,5,9)
    c = (0,1,2,3,7,6,11,5,10,4,8,9)
    if no:
        c = (*c[:8],c[11],c[9],c[10],c[8])
    rows = tuple(tuple(x+1 for x in col[i::4]) for col in (a,b,c) for i in range(4))
    rows = (tuple(sorted(rows[1],key=lambda x:(x>4,x!=10))),rows[0],*rows[2:])
    split = Split(rows,by_color=True)
    assert split.program.marker==4 and split.rows[0][1]==10
    assert not linear(rows) and linear(split.program.circuit().clauses)
    return tuple(tuple(next(i for i in range(4) if x in rows[4*j+i])
                       for j in range(3)) for x in range(1,13)),9,split


def ring(m):
    assert m>=2
    return tuple((3*i+r,3*i+c,3*((i+int((r,c)==(0,1)))%m)+(r+c)%3)
                 for i in range(m) for r in range(3) for c in range(3))


def enumerate_all(triples,bit,projected):
    n = len(set(t[0] for t in triples))
    return {row for row in combinations(range(len(triples)),n)
            if all(len({triples[e][j] for e in row})==n for j in range(3-int(projected)))
            and (9 in row)==bit}


def twelves():
    for no in (False,True):
        triples,marker,split = small_program(no)
        for projected in (True,False):
            engine = SharedColorTable(triples,marker,projected=projected)
            goal = (6,8) if projected else (1,2-2*int(no))
            assert engine.counts()==goal
            table = [engine.table(())]
            for mask in range(1,1<<len(triples)):
                flag = mask & -mask
                table.append(engine.merge(table[mask^flag],engine.leaf(flag.bit_length()-1)))
            for mask,t in enumerate(table):
                other = table[engine.full ^ mask]
                assert t.boundary==other.boundary
                root = engine.merge(t,other)
                assert root.total()==goal
                if mask not in (0b101010101010,17,0,engine.full):
                    continue
                for b,n in enumerate(goal):
                    words = {engine.unrank(root,b,index) for index in range(n)}
                    assert len(words)==n and words==enumerate_all(triples,b,projected)
                    if not projected:
                        for edges in words:
                            bits = sum(1<<e for e in edges)
                            assert split.decode(split.lift(bits))==bits
            print("program, projected, counts, bipartitions, peak",int(no),projected,goal,len(table),engine.peak)
        # Verify the labelled join even when one child exposes several edges of one color.
        assert engine.join([1,3,5,6,8,9])==goal


def rings():
    for m in (2,3,4,8,32,128,256):
        triples = ring(m)
        engine = SharedColorTable(triples,1,width=12)
        table = engine.table(range(9*m))
        assert table.total()==(1<<m,1)
        assert engine.join(range(9*(m//2)))==table.total()
        prior = SharedColorTable(triples,1,projected=True)
        assert prior.counts()==(4*6**(m-1),2*6**(m-1))
        rng = Random(23854+m)
        for b in (0,1):
            for _ in range(4):
                selection = engine.draw(rng,bit=b,root=table)
                assert len(selection)==3*m and (1 in selection)==b
                for i in range(3):
                    assert {triples[j][i] for j in selection}==set(range(3*m))
        if m<=8:
            words = {engine.unrank(table,0,i) for i in range(1<<m)}
            assert len(words)==1<<m
        print("ring, peak, off-bitlength, on",m,engine.peak,table.total()[0].bit_length(),table.total()[1])


def parallel():
    # Disjoint edge labels with identical incidences retain their multiplicity.
    rows = ((0,0,0),)*3+((1,1,1),)*2
    engine = SharedColorTable(rows,1)
    table = engine.table(range(5))
    assert table.total()==(4,2)
    assert len({engine.unrank(table,b,k) for b,n in enumerate((4,2)) for k in range(n)})==6
    assert SharedColorTable(((1,1,1),(2,2,2)),0).counts()==(0,1)
    assert SharedColorTable(((1,1,1),(1,2,2)),0).counts()==(0,0)


if __name__=="__main__":
    parallel()
    twelves()
    rings()
