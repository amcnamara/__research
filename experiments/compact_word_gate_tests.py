"""Finite factors of the Elkasapy and Yehuda recurrences used inside braid gates."""
from marked_twist_certificates import table, elements


inverse = [row.index(0) for row in table]


def fibonacci(g,h):
    x, y = inverse[h], table[g][table[h][inverse[g]]]
    first = (x,y)
    rows = []
    while (x,y) not in rows:
        rows.append((x,y))
        x,y = table[x][y], table[inverse[x]][inverse[y]]
    assert (x,y) == first and len(rows) == 6
    assert all(x != 0 for x,_ in rows)
    return rows


def local_rotations(g,h):
    p, q = g, table[h][table[g][inverse[h]]]
    def value(x,y):
        return table[x][table[x][table[inverse[y]][inverse[x]]]]
    state = tuple(value(x,y) for x,y in
                  ((p,q),(q,p),(inverse[q],inverse[p]),(inverse[p],inverse[q])))
    original = state
    rows = [state]
    for delta in (1,2):
        state = tuple(table[x][state[i ^ delta]] for i,x in enumerate(state))
        rows.append(state)
    assert state == original and all(row[0] for row in rows)
    return rows[:2]


def reduced(word):
    out = []
    for x in word:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def inv_word(word):
    return tuple(-x for x in reversed(word))


def evaluate(word,g,h):
    values = {1:g, -1:inverse[g], 2:h, -2:inverse[h]}
    current = 0
    for x in word:
        current = table[current][values[x]]
    return current


def substitutions(word,rule):
    return tuple(rule[abs(x)-1] * (1 if x > 0 else -1) for x in word)


def direct(rows_f,rows_y):
    a,b = (-2,), (1,2,-1)
    u = (1,1,-2,-1)
    for n in range(10):
        assert (evaluate(a,1,16),evaluate(b,1,16)) == rows_f[n%6]
        assert evaluate(u,16,table[1][table[16][inverse[1]]]) == rows_y[n%2][0]
        a,b = reduced(a+b), reduced(inv_word(a)+inv_word(b))
        rule = (2,1) if n%2 == 0 else (-2,-1)
        u = reduced(u+substitutions(u,rule))


if __name__ == '__main__':
    assert elements[1] == (0,1,3,4,2) and elements[16] == (1,2,3,4,0)
    first = fibonacci(1,16)
    second = local_rotations(16,1)
    direct(first,second)
    print("nonidentity finite evaluations, exact periods 6 and 2; "
          "20 reductions of explicit words checked against their recurrences")
