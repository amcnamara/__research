"""Check common-table phase queries, all Walsh layers, and the final read of that table."""

from fractions import Fraction
from math import isqrt, prod


def walsh_layer(amplitude, width):
    """The literal tensor of one-qubit Hadamards with its common denominator suppressed."""
    step = 1
    for _ in range(width):
        for block in range(0, len(amplitude), 2*step):
            for left in range(block, block+step):
                right = left+step
                a,b = amplitude[left],amplitude[right]
                amplitude[left],amplitude[right] = a+b,a-b
        step *= 2


def run(bits, layers):
    size = len(bits)
    width = size.bit_length()-1
    assert size==1<<width
    state = [1]*size
    for _ in range(layers):
        for z,bit in enumerate(bits):
            if bit:
                state[z] = -state[z]
        walsh_layer(state,width)
    norm = size**(layers+1)
    assert sum(x*x for x in state)==norm
    support = [i for i,x in enumerate(state) if x]
    accepted = sum(x*x for x,bit in zip(state,bits,strict=True) if bit)
    return Fraction(accepted,norm),support,len({abs(state[i]) for i in support})


def exhaustive():
    census = []
    for width in range(1,5):
        size=1<<width
        forbidden=midpoint=0
        for word in range(1<<size):
            bits=[(word>>z)&1 for z in range(size)]
            mass,_,_=run(bits,width)
            forbidden += mass.denominator < 3*mass.numerator < 2*mass.denominator
            midpoint += 2*mass.numerator==mass.denominator
        census.append((forbidden,midpoint))
    assert census[0]==(0,0) and census[1]==(6,6) and census[2][0]==34
    assert run([0,0,1,1],2)[0]==Fraction(1,2)
    assert run([0,0,0,0,0,1,1,1],3)[0]==Fraction(27,64)
    return census


def path_table(word, length):
    path = word & ((1<<length)-1)
    return (path & (path>>1)).bit_count() & 1


def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]


def path_certificate(width, layers, prime):
    """An explicit Boolean table evaluable at any named address, with its exact acceptance."""
    assert prime<=width+1 and (layers+1)%prime and prime in primes(prime)
    if prime==2:
        return lambda x: x&1, Fraction(1,2)
    if prime==3:
        assert width>=4
        return lambda x: path_table(x,2)^path_table(x>>2,2), Fraction(3,8)
    length=prime-1
    return lambda x: path_table(x,length), Fraction((1<<(length//2))-1,2<<(length//2))


def concrete_widths():
    results=[]
    for width in range(2,15):
        if width==3:
            bits=[0,0,0,0,0,1,1,1]
            expected=Fraction(27,64)
        elif width%2==0:
            bits=[i&1 for i in range(1<<width)]
            expected=Fraction(1,2)
        else:
            size=1<<((width-1)//2)
            bits=[path_table(i,width-1) for i in range(1<<width)]
            expected=Fraction(size-1,2*size)
            _,before,_=run([path_table(i,width-1) for i in range(1<<(width-1))],width-1)
            assert len(before)==1
        actual,_,_=run(bits,width)
        assert actual==expected and 1<3*actual<2
        results.append((width,str(actual)))
    return results


def polynomial_remainder(word,modulus):
    while word.bit_length()>=modulus.bit_length():
        word ^= modulus << (word.bit_length()-modulus.bit_length())
    return word


def relatively_prime(a,b):
    while b:
        a,b = b,polynomial_remainder(a,b)
    return a==1


def polynomials(n):
    sequence=[1,2]
    while len(sequence)<=n:
        sequence.append((sequence[-1]<<1)^sequence[-2])
    return sequence


def binary_rank(rows):
    pivots={}
    for row in rows:
        while row:
            highest=row.bit_length()-1
            if highest not in pivots:
                pivots[highest]=row
                break
            row ^= pivots[highest]
    return len(pivots)


def multiply_path(rows):
    return [(rows[i-1] if i else 0) ^ (rows[i+1] if i+1<len(rows) else 0) for i in range(len(rows))]


def rank_and_time():
    sequence=polynomials(2048)
    moduli=checks=concrete=0
    for prime in primes(130)[1:]:
        length=prime-1
        for layers in range(2049):
            assert relatively_prime(sequence[length],sequence[layers])==bool((layers+1)%prime)
            moduli+=1
        current=[1<<i for i in range(length)]
        previous=[0]*length
        for layers in range(2*prime):
            assert (binary_rank(current)==length)==bool((layers+1)%prime)
            if layers==length:
                assert not any(current)
            previous,current = current,[x^y for x,y in zip(multiply_path(current),previous,strict=True)]
            checks+=1
    for width in range(4,9):
        for layers in range(2*width+1):
            for prime in primes(width+1):
                if (layers+1)%prime:
                    table,target=path_certificate(width,layers,prime)
                    bits=[table(i) for i in range(1<<width)]
                    assert run(bits,layers)[0]==target and 1<3*target<2
                    concrete+=1
    # Include a clock which deliberately defeats every short certificate up to 31.
    clock = prod(primes(31))-1
    prime=next(p for p in primes(258) if (clock+1)%p)
    assert prime==37
    table,target=path_certificate(257,clock,prime)
    assert all(table(x)==table(x|1<<256) for x in range(123))
    return moduli,checks,concrete,clock,prime,str(target)


if __name__=='__main__':
    print('Complete common-table census (forbidden, midpoint) through width four',exhaustive(),flush=True)
    print('Literal growing countercompletions (width, acceptance)',concrete_widths(),flush=True)
    print('Binary polynomial gcds, actual matrix ranks, full gate controls, long clock and counterexample',rank_and_time())
