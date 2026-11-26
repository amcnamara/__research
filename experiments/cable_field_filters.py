"""Check cable relations and marked wreath-product counts on actual peripheral tables."""

from itertools import product
from math import gcd
from random import Random

from unmarked_icosahedral_fillings import powers, table


def torus_representations(r, s, group, cyclic, one):
    a = next(i for i in range(r) if (1-s*i) % r == 0)
    b = (1-s*a)//r
    def power(x, exponent):
        return cyclic[x][exponent % len(cyclic[x])]
    rows = {}
    for x, y in product(range(60), repeat=2):
        fiber = power(x,r)
        if fiber == power(y,s):
            meridian = group[power(x,a)][power(y,b)]
            longitude = group[fiber][power(meridian,-r*s)]
            rows.setdefault(meridian,[]).append((x,y,longitude))
    return rows


def wreath_check(rows, group, cyclic, one):
    rng = Random(823)
    p = 30
    ident = ((one,)*p, 0)
    def mul(x,y):
        return (tuple(group[v][y[0][(i-x[1]) % p]] for i,v in enumerate(x[0])),
                (x[1]+y[1]) % p)
    def inv(x):
        return (tuple(cyclic[x[0][(i+x[1]) % p]][-1] for i in range(p)), -x[1] % p)
    def wpow(x,n):
        out = ident
        while n:
            if n & 1:
                out = mul(out,x)
            x = mul(x,x)
            n //= 2
        return out
    def relabel(x,gauge):
        return mul(mul(gauge,x),inv(gauge))

    tests = 0
    for m, options in sorted(rows.items()):
        t = ((m,)+(one,)*(p-1),1)
        for j in range(3):
            selected = [options[-1]]*p if j == 0 else rng.choices(options,k=p)
            l = (tuple(v[2] for v in selected),0)
            gauge = (tuple(rng.randrange(60) for _ in range(p)),0)
            mword = relabel(((m,)*p,0),gauge)
            lg = relabel(l,gauge)
            tg = relabel(t,gauge)
            assert wpow(tg,p) == mul(mword,wpow(lg,p))
            mu = mul(tg,inv(lg))
            cycle_product = wpow(mu,p)[0][0]
            expected = len(cyclic[m]) == 2 and sum(row[2] == m for row in selected)%2 == 0
            assert (len(cyclic[cycle_product]) == 2) == expected
            tests += 1
    return tests


def transfer_power(rows,cyclic,one):
    for m, options in rows.items():
        if len(cyclic[m]) != 2:
            continue
        a = sum(row[2] == one for row in options)
        b = sum(row[2] == m for row in options)
        assert a+b == len(options)
        even, odd = 1, 0
        for _ in range(30):
            even,odd = a*even+b*odd,b*even+a*odd
        assert even == ((a+b)**30+(a-b)**30)//2
        assert (even>1) == (len(options)>1)


def sharpness(group, cyclic, torus_tables, one):
    cases = 0
    for p in range(2,121,2):
        if p%30 == 0:
            continue
        r = next(i for i in (3,5) if p%i)
        s = next(i for i in range(60) if len(cyclic[i])==r)
        inverter = next(i for i in range(60) if len(cyclic[i])==2
                        and group[group[i][s]][i] == cyclic[s][-1])
        meridian = cyclic[s][p%r]
        source = torus_tables[2,5] if r == 3 else torus_tables[2,3]
        assert any(len(cyclic[row[2]]) == r for row in source[meridian])
        for q in range(-7,8):
            if gcd(p,q) != 1:
                continue
            longitude = cyclic[s][-q%r]
            assert group[cyclic[meridian][q%r]][cyclic[longitude][p%len(cyclic[longitude])]] == one
            a = pow(q,-1,p)
            b = (1-a*q)//p
            candidate = group[group[cyclic[inverter][a%2]][cyclic[meridian][b%r]]][cyclic[longitude][-a%len(cyclic[longitude])]]
            assert len(cyclic[candidate]) == 2
            cases += 1
    return cases


if __name__ == '__main__':
    _, _, group, one = table()
    cyclic = powers(group, one)
    tables = {k:torus_representations(*k,group,cyclic,one)
              for k in ((2,3),(2,5),(3,5),(3,7),(5,6))}
    checks = 0
    for rows in tables.values():
        checks += wreath_check(rows,group,cyclic,one)
        transfer_power(rows,cyclic,one)
    n = sharpness(group,cyclic,tables,one)
    print(f'{n} even-winding sharpness cases with actual A5 peripheral realizers')
    print(f'{checks} independently relabelled 30-sheet wreath assignments; '
          'five torus-knot representation tables with exact even-parity transfer')
