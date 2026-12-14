"""Check dynamic formal degree and the two semantic child tests.

The Boolean equations are included.  A square-free row can be multiplied
at cap D only if its present degree is below D.  This is the image of
formal PC after reducing powers (including degree losses), not a single
Macaulay lift.  Only low-dimensional examples use dense elimination.
"""
from itertools import combinations, product


def rows(k, pin=None):
    n = k*(k+1)+1
    z = 1 << (n-1)
    blocks = [tuple(1 << ((k+1)*j+i) for i in range(k+1)) for j in range(k)]
    equations = [{x|v for v in B[t+1:]} for B in blocks for t,x in enumerate(B[:-1])]
    equations += [set(C) | {0 if i < k else z} for i,C in enumerate(zip(*blocks))]
    if pin is not None:
        equations.append({z,0} if pin else {z})
    return n,equations


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def reduce_row(space, v):
    while v:
        h = v.bit_length()-1
        if h not in space:
            break
        v ^= space[h]
    return v


def closure(n, equations, d, target):
    mon = [sum(1<<i for i in I) for r in range(d+1) for I in combinations(range(n),r)]
    pos = {x:i for i,x in enumerate(mon)}
    room = sum(x.bit_count() < d for x in mon)
    space = {}
    todo = [sum(1<<pos[t] for t in f) for f in equations]
    initial = len(todo)
    after_fall = False
    shifts = [[1<<pos[t | (1<<j)] for t in mon[:room]] for j in range(n)]
    while todo:
        old = todo.pop()
        v = reduce_row(space,old)
        if not v:
            continue
        h = v.bit_length()-1
        space[h] = v
        if h < room:
            after_fall |= old.bit_length() > room
            indices = list(positions(v))
            for shift in shifts:
                y = 0
                for i in indices:
                    y ^= shift[i]
                todo.append(y)
    assert len(space) >= initial
    return (not reduce_row(space,1<<pos[target]),len(space),after_fall)


def degrees():
    caps = {2:(3,2,2), 3:(3,3,3), 4:(3,3,3), 5:(None,None,None)}
    for k in range(2,6):
        for pin in (None,0,1):
            n,E = rows(k,pin)
            # Open parent forces z, true child forces each dummy edge absent.
            # False child forces one to vanish.
            goal = (1 << (n-1)) if pin is None else (0 if pin else (1 << k))
            runs = []
            for d in (2,3):
                runs.append(closure(n,E,d,goal))
                if runs[-1][0]:
                    break
            obtained = 1+len(runs) if runs[-1][0] else None
            assert obtained == caps[k][(None,0,1).index(pin)] and runs[-1][-1]
            print('formal PC k, pin, (obtained,dimension,reused fall) from cap two',
                  k,pin,runs,flush=True)


def local_gates():
    # The terms are evaluated freely, before imposing any of the gates.
    for a,b,w in product((0,1),repeat=3):
        corners = ((1^w)*a*b, w*(1^a), w*(1^b))
        assert corners[0] ^ corners[1] ^ a*corners[2] == w ^ a*b
        assert a*b*w == a*b*(a^b^w)
    # The three-edge pigeon plus at-most-one rows give the parity equation.
    for a,b,c in product((0,1),repeat=3):
        assert (1+a)*(1+b)*(1+c)%2 ^ a*b ^ a*c ^ b*c ^ a*b*c == 1^a^b^c
    print('AND extraction, parity corner and three-edge transfer passed')


if __name__ == '__main__':
    local_gates()
    degrees()
