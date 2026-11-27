"""Joint left-kernel conditioning and quadratic-cut survival checks."""
from itertools import combinations,product
from random import Random
from first_jet_density import bilinear,dot,rank,vol,wedge,contract
from typed_jet_density import reducer


def apply(rows,x):
    return sum(dot(rr,x) << j for j,rr in enumerate(rows))


def left_flag_census():
    n = 3
    charts = ((1,1,1),(2,3,2))
    masks = (5,7)
    def basis_bits(lines):
        return [l << (2*i) for i,l in enumerate(lines)]
    def check(rows):
        flags = []
        zero = []
        for lines,active in zip(charts,masks):
            xs = basis_bits(lines)
            ys = basis_bits([1 if x != 1 else 2 for x in lines])
            ker = [z for z in (1,2,3) if all(not dot(z,apply(rows,x)) for x in xs)]
            if len(ker) != 1:
                return None
            flags.extend(ker)
            cov = set()
            for i in range(n):
                if (active>>i)&1:
                    cov ^= contract(vol(xs[:i]+[ys[i]]+xs[i+1:]),rows)
            zero.append(not cov)
        return tuple(flags),all(zero)
    direct = [0,0]
    for rows in product(range(1<<(2*n)),repeat=2):
        result = check(rows)
        if result and result[0][0] != result[0][1]:
            direct[result[1]] += 1
    conditioned = [0,0]
    # Every direct pair of left rows has the same law after the row-basis change.
    for _ in range(6):
        for bits in product(range(1<<n),repeat=2):
            rows = [sum(((l>>1 | (l&1)<<1) << (2*i)) for i,l in enumerate(lines) if (z>>i)&1)
                    for z,lines in zip(bits,charts)]
            result = check(rows)
            if result:
                assert result[0] == (1,2)
                conditioned[result[1]] += 1
    assert direct == conditioned and all(direct)
    return direct


def homogeneous_characters():
    rng = Random(86)
    count = 0
    for n in (3,4,5):
        for _ in range(100):
            tags = [rng.randrange(8) for _ in range(n)]
            edges = [p for p in combinations(range(n),2) if rng.randrange(2)]
            constraints = [rng.randrange(1<<n) for _ in range(rng.randrange(4))]
            allowed = [v for v in range(1<<n) if not apply(constraints,v)]
            # Every 3-bit character of the leftover 3-dimensional kernel covector is nonnegative.
            for eta in range(8):
                support = [(i,j) for i,j in edges if rank([tags[i],tags[j],eta])==3]
                signed = sum((-1)**(sum(( ((x>>i)&1)*((y>>j)&1) ^ ((x>>j)&1)*((y>>i)&1))
                                         for i,j in support)%2) for x,y in product(allowed,repeat=2))
                assert signed >= 0
                count += 1
    return count


def fuser(lines,basis):
    a,b = basis
    parts = {0:(0,0),a:(1,0),b:(0,1),a^b:(1,1)}
    return (a if all(parts[x][0] for x in lines) else 0) ^ (b if all(parts[x][1] for x in lines) else 0)


def decoding():
    rng = Random(7741)
    cases = 0
    for l in (1,2,3):
        other = 1 if l != 1 else 2
        s = 6
        for _ in range(12):
            coeffs = {supp for d in range(3) for supp in combinations(range(s+9),d) if rng.randrange(2)}
            after = set()
            for supp in coeffs:
                packet = [other if i in supp else l for i in range(s,s+9)]
                tag = fuser([fuser(packet[i:i+3],(1,2)) for i in range(0,9,3)],(1,3))
                assert tag in (0,l)
                if tag:
                    after ^= {tuple(i for i in supp if i<s)}
            assert {e for e in after if len(e)==2} == {e for e in coeffs if len(e)==2 and max(e)<s}
            cases += 1
    return cases


if __name__ == '__main__':
    print(f'{left_flag_census()} direct/conditioned joint left-stratum counts, {homogeneous_characters()} '
          f'nonnegative restricted characters, {decoding()} full quadratic decoder tests passed')
