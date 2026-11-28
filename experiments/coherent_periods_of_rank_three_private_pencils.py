"""Check Boolean branching matrices, private-fiber ranks, and Fourier equations."""
from random import Random

from odd_characteristic_equations_on_a_free_mask import multiply


def trace(value, poly):
    out, z = 0, value
    for _ in range(poly.bit_length()-1):
        out ^= z
        z = multiply(z,z,poly)
    assert out in (0,1)
    return out


def horner(value, coefficients, poly):
    acc = 0
    for c in reversed(coefficients):
        acc = multiply(acc,value,poly)^c
    return trace(acc,poly)


def affine_at(form, bits):
    return (form & 1) ^ (((form >> 1) & bits).bit_count() % 2)


def anchor_matrix(images, coefficients, modulus):
    # An affine entry has its constant at bit 0 and test-bit coefficients above it.
    r = modulus.bit_length()-1
    next_vertex = 1
    arcs = []
    def layer():
        nonlocal next_vertex
        result = list(range(next_vertex,next_vertex+r+1))
        next_vertex += r+1
        return result
    previous = layer()
    for i in range(r):
        if coefficients[-1] >> i & 1:
            arcs.append((0,previous[i],1))
    arcs.append((0,previous[r],1))
    for c in reversed(coefficients[:-1]):
        following = layer()
        for i in range(r):
            entries = [multiply(1 << i,image,modulus) for image in images]
            for j in range(r):
                form = sum(((value >> j) & 1) << (1+k) for k,value in enumerate(entries))
                if form:
                    arcs.append((previous[i],following[j],form))
        for j in range(r):
            if c >> j & 1:
                arcs.append((previous[r],following[j],1))
        arcs.append((previous[r],following[r],1))
        previous = following
    sink = next_vertex
    for j in range(r):
        if trace(1 << j,modulus):
            arcs.append((previous[j],sink,1))
    bottom = sink+1
    return bottom+1, ([(i,i,1) for i in range(bottom)] + arcs
                       + [(sink,bottom,1),(bottom,0,1)])


def evaluated_rows(template, bits, last_bit):
    size, entries = template
    rows = [0]*size
    for u,v,form in entries:
        rows[u] ^= affine_at(form,bits) << v
    rows[-1] ^= last_bit << (size-1)
    return rows


def rank(vectors):
    pivots = {}
    for z in vectors:
        while z:
            j = z.bit_length()-1
            if j not in pivots:
                pivots[j] = z
                break
            z ^= pivots[j]
    return len(pivots)


def transposed(rows, width):
    cols = [0]*width
    for i,z in enumerate(rows):
        while z:
            b = z & -z
            cols[b.bit_length()-1] |= 1 << i
            z ^= b
    return cols


def double(rows):
    size = len(rows)
    return [v << size for v in rows]+transposed(rows,size)


def split_pencil(template, inputs, fixed):
    # A fresh leaf per occurrence, even when several inputs affect the same entry.
    size, entries = template
    leaves = [[] for _ in range(inputs)]
    updates, hosts = [], []
    for u,v,form in entries:
        for j in range(inputs):
            if form >> (j+1) & 1:
                leaves[j].append(len(updates))
                updates.append([(u,size+v),(size+v,u)])
                hosts.append(j)
    equality, roots = [], []
    for j,group in enumerate(leaves):
        nodes = []
        for _ in range(max(1,len(group))):
            nodes.append(len(updates))
            updates.append([])
            hosts.append(j)
        roots.append(nodes[0])
        equality.extend(zip(nodes,nodes[1:]))
        equality.extend(zip(group,nodes))
    scalars = []
    for u,v in equality:
        slot = 2*size+len(scalars)
        updates[u].append((slot,slot))
        updates[v].append((slot,slot))
        scalars.append(1)
    for j,desired in fixed.items():
        slot = 2*size+len(scalars)
        updates[roots[j]].append((slot,slot))
        scalars.append(1^desired)
    for sparse in updates:
        support = {}
        for u,v in sparse:
            support[u] = support.get(u,0) ^ (1 << v)
        assert rank(support.values()) <= 3
    return updates,hosts,scalars,equality


def fourier(integers):
    values = integers.copy()
    step = 1
    while step < len(values):
        for start in range(0,len(values),2*step):
            for j in range(start,start+step):
                a,b = values[j],values[j+step]
                values[j],values[j+step] = a+b,a-b
        step *= 2
    return values


def instance(r, modulus, seed):
    rng = Random(seed)
    q = 1 << r
    images = [rng.randrange(q) for _ in range(r)] + [1 << j for j in range(r)]
    def image(bits):
        total = 0
        for j,z in enumerate(images):
            if bits >> j & 1:
                total ^= z
        return total
    while True:
        coefficients = [rng.randrange(q) for _ in range(8)]
        g = [horner(z,coefficients,modulus) for z in range(q)]
        clashes = [sum(a != g[z^d] for z,a in enumerate(g)) for d in range(1,q)]
        if min(clashes) >= q//4:
            break
    table = [g[image(x)] for x in range(q*q)]
    template = anchor_matrix(images,coefficients,modulus)
    for x,expected in enumerate(table):
        rows = evaluated_rows(template,x,0)
        assert (rank(rows) == len(rows)) == bool(expected)
    old_u = rng.randrange(1,q)
    true_v = image(old_u)
    anchors = [0]+[rng.randrange(q*q) for _ in range(8*r)]
    allowed = []
    for v in range(q):
        shift = old_u | (v << r)
        if all(table[a^shift] == table[a] for a in anchors):
            allowed.append(v)
    assert allowed == [true_v]
    sign = [1-2*b for b in table]
    amplitudes = fourier(sign)
    local = fourier([1-2*b for b in g])
    for outcome,amplitude in enumerate(amplitudes):
        beta = outcome >> r
        alpha = sum(((v & beta).bit_count() % 2) << j for j,v in enumerate(images[:r]))
        assert amplitude == (q*local[beta] if outcome % q == alpha else 0)
    for d in range(1,q):
        mass = sum(a*a for i,a in enumerate(amplitudes) if ((i >> r) & d).bit_count() % 2)
        assert mass*q == clashes[d-1] * (q*q)**2
    observations = rng.choices(range(q*q),weights=[a*a for a in amplitudes],k=12*r)
    remaining = []
    for v in range(q):
        if all(((outcome >> r) & v).bit_count() % 2 == ((outcome % q) & old_u).bit_count() % 2
               for outcome in observations):
            remaining.append(v)
    assert remaining == allowed
    # Add the pin to one YES or NO copy after measuring the hidden relation.
    assert [v for v in allowed if v & 1 == true_v & 1] == allowed
    assert not [v for v in allowed if v & 1 != true_v & 1]
    return template,images,table,old_u,true_v,len(anchors)


def check_full_matrix():
    r = 3
    template,_,table,old_u,_,_ = instance(r,0b1011,301)
    updates,hosts,scalars,equality = split_pencil(template,2*r,{i:(old_u >> i) & 1 for i in range(r)})
    last = 1 ^ table[0]
    size = template[0]
    base = double(evaluated_rows(template,0,last))
    base += [bit << (2*size+j) for j,bit in enumerate(scalars)]
    rhs = 1 << (size-1)
    rhs |= ((1 << len(scalars))-1) << (2*size)
    def specialization(guard_values):
        rows = base.copy()
        for val,changes in zip(guard_values,updates):
            if val:
                for i,j in changes:
                    rows[i] ^= 1 << j
        return rows
    patterns = [(x,[((x >> j) & 1) for j in hosts]) for x in range(1 << (2*r))]
    for x,guards in patterns:
        rows = specialization(guards)
        augmented = [z | (((rhs >> i) & 1) << len(rows)) for i,z in enumerate(rows)]
        passes = x % (1 << r) == old_u and table[x] == table[0]
        assert (rank(rows) == len(rows)) == passes
        assert (rank(rows) == rank(augmented)) == passes
    # A single occurrence copy disagrees with its equality tree.
    _, guards = patterns[old_u]
    broken = guards.copy()
    broken[0] ^= 1
    rows = specialization(broken)
    assert any(z == 0 and (rhs >> i) & 1 for i,z in enumerate(rows))
    return len(updates),len(base),len(equality)


if __name__ == '__main__':
    guards,size,links = check_full_matrix()
    print(f'Every update rank checked on {guards} guards; {size} symmetric private rows and {links} equalities.')
    for r,modulus,seed in ((3,0b1011,301),(4,0b10011,401),(5,0b100101,501)):
        template,_,_,u,v,k = instance(r,modulus,seed)
        print(f'{r}+{r} live bits, determinant order {template[0]}, {k} anchors, recovered ({u},{v}).')
