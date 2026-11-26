"""Balanced rigid-block commutators in signed Fox and non-real finite color actions."""
from itertools import product
from random import Random

from alexander_trivial_gate_compiler import commutator, fox, inverse


def inflate(word, width):
    result = ()
    for term in word:
        start = (abs(term) - 1) * width
        block = tuple(start + row + col + 1 for row in range(width)
                      for col in reversed(range(width)))
        result += block if term > 0 else inverse(block)
    return result


def canonical(a, b, c, d):
    raw = tuple(x % 7 for x in (a, b, c, d))
    return min(raw, tuple(-x % 7 for x in raw))


def mul(g, h):
    a, b, c, d = g
    e, f, j, k = h
    return canonical(a*e+b*j, a*f+b*k, c*e+d*j, c*f+d*k)


def inv(g):
    a, b, c, d = g
    return canonical(d, -b, -c, a)


def conjugate(g, h):
    return mul(inv(h), mul(g, h))


def evaluate(data, word):
    values = list(data)
    for term in word:
        i = abs(term)-1
        a, b = values[i:i+2]
        if term > 0:
            values[i:i+2] = b, conjugate(a, b)
        else:
            values[i:i+2] = conjugate(b, inv(a)), a
    return values


def prod(values):
    result = canonical(1, 0, 0, 1)
    for x in values:
        result = mul(result, x)
    return result


def main():
    identity = canonical(1, 0, 0, 1)
    u, v = canonical(1, 1, 0, 1), canonical(1, 0, -1, 1)
    group = {canonical(a,b,c,d) for a,b,c,d in product(range(7),repeat=4)
             if (a*d-b*c) % 7 == 1}
    colors = sorted({conjugate(u, h) for h in group})
    assert len(group) == 168 and len(colors) == 24 and v in colors
    assert set(colors).isdisjoint(inv(g) for g in colors)
    generated = {identity}
    for _ in range(len(group)):
        old = len(generated)
        generated |= {mul(g,h) for g in generated for h in (u,v)}
        if len(generated) == old:
            break
    assert generated == group
    a, b = (1, 1), (2, 1, 1, -2)
    beta = commutator(a, b)
    checks = 0
    for width in (2, 4, 6):
        word = inflate(beta, width)
        for signs in ([1,-1]*(3*width//2),
                      ([1]*(width//2)+[-1]*(width//2))*3):
            assert fox(signs, word) == fox(signs, ())
            checks += 1
    assert fox([1]*6, inflate(beta,2)) != fox([1]*6, ())
    word = inflate(beta,4)
    passive = [u,inv(u),v,inv(v)]
    rng = Random(22921)
    moved = 0
    for _ in range(120):
        active = [[rng.choice(colors),inv(rng.choice(colors)),u,inv(u)] for _ in range(2)]
        left, right = map(prod, active)
        initial = passive + active[0] + active[1]
        output = evaluate(initial,word)
        noncommute = mul(left,right) != mul(right,left)
        assert (output[:4] != passive) == noncommute
        exterior = [inv(x) for x in reversed(initial)]
        assert prod(initial+exterior) == identity
        assert evaluate(initial+exterior,word) == output+exterior
        moved += noncommute
    assert moved > 0
    print(f"{checks} full signed Laurent matrix identities, unbalanced control detected, "
          f"{moved}/120 moved generating PSL(2,7) tuples in a non-inverse-closed class")


if __name__ == "__main__":
    main()
