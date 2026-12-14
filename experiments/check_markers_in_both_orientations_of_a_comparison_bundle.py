"""Share each anonymous signed input between exact normalized local images."""
from collections import Counter
from random import Random

from check_mixed_loads_at_the_two_numbered_kernel_exchanges import local
from two_prime_loads_and_the_signed_five_port import recover, signed_row


def glue(counts,q,t,rng):
    forms = local(q,None)
    v = forms[1]
    column = (v & -2).bit_length()-1
    assert column>0
    table = {i:(1 if not i else rng.getrandbits(158))
             for i in range(max(forms).bit_length())}

    def substitute(x):
        z = 0
        while x:
            j = x.bit_length()-1
            z ^= table[j]
            x ^= 1<<j
        return z

    table[column] ^= t^substitute(v)
    assert substitute(v)==t
    counts.update(map(substitute,forms))


def test(seed=555121):
    rng = Random(seed)
    counts = Counter()
    inputs = [rng.getrandbits(147) for _ in range(6)]
    for i,t in enumerate(inputs):
        for j in range(6-i):
            glue(counts,3,t^rng.randrange(2),rng)
        for j in range(5):
            glue(counts,5,t^int(j<i),rng)
    for i,t in enumerate(inputs):
        p = recover(counts,t)
        r = recover(counts,t^1)
        print(i,p,r)
        assert p==(6-i,i,5-i) and r==(6-i,5-i,i)
    for k in (0,1):
        from check_mixed_loads_at_the_two_numbered_kernel_exchanges import embed
        more = counts.copy()
        more.update(embed(local(5,k),rng))
        for flip in (0,1,21,57,63):
            oriented = tuple(x^(flip>>j&1) for j,x in enumerate(inputs))
            a,c = signed_row(more,oriented)
            for b in range(64):
                actual = k+sum((5-i if b>>i&1 else i) for i in range(6))
                answer = c+sum(ai for i,ai in enumerate(a) if (b^flip)>>i&1)
                assert not (actual-answer)%5
    print("signed affine values",2*5*64)


if __name__=="__main__":
    test()
