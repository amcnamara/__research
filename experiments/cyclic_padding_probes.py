"""Check unwrapped division, CRT parity probes and simultaneous generic local sections."""
from itertools import product
from math import prod
from cyclic_euler_norms import addexps, bits, compile_cyclic, times
from cyclic_quotient_descent import binpow, divide, mul, modular_power


def models(n, rows):
    return [w for w in product(range(2), repeat=n)
            if all(any(w[abs(a)-1] == (a > 0) for a in clause) for clause in rows)]


def probe_cases():
    counts = [0, 0, 0]
    for n, rows in [(1, []), (1, [()]), (1, [(1,)]), (1, [(1,),(-1,)]),
                    (2, [(1,2)]), (2, [(-1,2),(1,-2)]), (2, [(1,),(-2,)]),
                    (2, [(2,),(-2,)])]:
        ps = [7,23][:n]
        f, L, d, _ = compile_cyclic(n, rows)
        r = L//prod(ps)
        H = 1 ^ binpow(f, 2**d-1, 1, mul)
        B = 1 | (1 << L)
        R = divide(H, B)[1]
        solutions = models(n, rows)
        residues = [{j*j % p for j in range(1, p)} for p in ps]
        statuses = [[None if a == 0 else int(a not in Q) for a in range(p)]
                    for p, Q in zip(ps, residues)]
        for addr in range(L):
            tag = (addr*pow(L//r,-1,r)) % r
            local = [row[(addr*pow(L//p,-1,p)) % p] for row,p in zip(statuses,ps)]
            wanted = (sum(all(t is None or t == bit for t, bit in zip(local, w))
                          for w in solutions) % 2) if tag else 0
            assert ((R >> addr) & 1) == wanted
            counts[0] += 1
            if tag and addr % (L//r) == 0:
                assert divide(H << (L-addr), B)[0] & 1 == wanted
                counts[1] += 1
        minimum = (r-1)*prod((p+1)//2 for p in ps)
        assert not solutions or R.bit_count() >= minimum
        assert (R.bit_count() == minimum) == (len(solutions) == 1)
        masks = [addexps((L//p)*j for j in Q) for p,Q in zip(ps,residues)]
        # Enumerate all multilinear binary weights: evaluate both cyclic trace and Boolean sum.
        for anf in range(1 << (1 << n)):
            W = 0
            for monomial in bits(anf):
                term = 1 << (L//r)
                for j in bits(monomial):
                    term = times(term, masks[j], L)
                W ^= term
            wanted = sum(sum(all(w[j] for j in bits(m)) for m in bits(anf)) for w in solutions) % 2
            assert times(W,R,L) & 1 == wanted
            counts[2] += 1
    return counts


def evaluate(poly, x, divisor):
    value = 0
    for i in bits(poly):
        value ^= modular_power(x, i, divisor)
    return value


def local_sections():
    count = 0
    for p in (7,23,31,47,71):
        residue = {j*j % p for j in range(1,p)}
        b = addexps(residue)
        nu = next(j for j in range(1,p) if j not in residue)
        P = (1 << p)-1
        first = divide(mul(1^b,2)^mul(b,1<<nu),P)[1]
        second = modular_power(first, nu, P)
        for bit, image in enumerate((first, second)):
            assert evaluate(b,image,P) == bit
            assert evaluate(P,image,P) == 0
            assert modular_power(image,p,P) == 1
            for t in (1, p-1, (1 << (p+1))+71):
                q, rem = divide(mul(modular_power(image,t,P), image),P)
                assert mul(q,P)^rem == mul(modular_power(image,t,P),image)
                assert rem == modular_power(image,t+1,P)
                count += 1
    return count


if __name__ == '__main__':
    a, b, c = probe_cases()
    print(f'{a} remainder addresses, {b} ordinary quotient constants, {c} cyclic weighted traces, '
          f'{local_sections()} reductions in unsplit local cyclotomic algebras')
