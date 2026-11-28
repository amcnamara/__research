"""Check the coefficient decoder against exhaustive Boolean-function truth tables."""
from itertools import combinations, product
from random import Random


def times_variable(poly, i):
    result=set()
    for support in poly:
        result.symmetric_difference_update({support | (1<<i)})
    return result


def evaluate(poly, word):
    return sum(term & word == term for term in poly) % 2


def times_linear(poly, word):
    result=set()
    for i in range(word.bit_length()):
        if word & (1<<i):
            result.symmetric_difference_update(times_variable(poly,i))
    return result


def linear_system(S,T,n):
    rows={m:0 for m in S}
    for i in range(n):
        for term in times_variable(T,i):
            rows[term]=rows.get(term,0) ^ (1<<i)
    return [(row,int(term in S)) for term,row in rows.items()]


def solve(rows,n):
    pivots={}
    for row,bit in rows:
        while row:
            i=row.bit_length()-1
            if i not in pivots:
                pivots[i]=(row,bit)
                break
            old,value=pivots[i]
            row^=old
            bit^=value
        if row==0 and bit:
            return []
    answers=[0]
    for i in range(n):
        if i not in pivots:
            answers += [w|(1<<i) for w in answers]
        else:
            r,b=pivots[i]
            answers=[w|((b^((w&r).bit_count()%2))<<i) for w in answers]
    return sorted(answers)


def controls():
    rng=Random(743)
    count=0
    for n in range(1,8):
        for _ in range(150):
            T=set(rng.sample(range(1<<n),rng.randrange(1,min(12,1<<n)+1)))
            w=rng.randrange(1<<n)
            S=times_linear(T,w)
            rows=linear_system(S,T,n)
            actual=solve(rows,n)
            support=[h for h in range(1<<n) if evaluate(T,h)]
            expected=solve([(h,(w&h).bit_count()%2) for h in support],n)
            assert actual==expected and w in actual
            assert len(actual)<=1<<max(m.bit_count() for m in T)
            count+=1
        for t in range(n+1):
            T=set(range(1<<t))
            assert len(solve(linear_system(set(),T,n),n))==1<<t
        if n>=2:
            T={0,(1<<n)-1}
            assert solve(linear_system(set(),T,n),n)==[0]
    return count


def row_checks():
    for bits,signs in product(product((0,1),repeat=3),repeat=2):
        a,b,c=(x^s for x,s in zip(bits,signs))
        assert (1^a^b^c^(a*b)^(a*c)^(b*c)) == int(a==b==c)


if __name__=='__main__':
    row_checks()
    print(f'{controls()} sparse consequences decoded; sharp nullity and all signed NAE rows checked.')
