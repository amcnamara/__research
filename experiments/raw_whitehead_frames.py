"""Check the four physical crossings, two clasp crossings, and a whole torus braid."""

from collections import Counter
from itertools import product

from unmarked_icosahedral_fillings import powers, table


_, _, mul, one = table()
cyclic = powers(mul, one)
involutions = [x for x, values in enumerate(cyclic) if len(values) == 2]
three_cycles = [x for x, values in enumerate(cyclic) if len(values) == 3]


def power(x, e):
    return cyclic[x][e % len(cyclic[x])]


def conjugate(x, h):
    return mul[mul[power(h, -1)][x]][h]


def pair_action(pair, h):
    return tuple(conjugate(x, h) for x in pair)


def crossing(word, i, sign):
    a, b = word[i:i + 2]
    if sign > 0:
        word[i:i + 2] = b, conjugate(a, b)
    else:
        word[i:i + 2] = conjugate(b, power(a, -1)), a


def two_cable(p, q, sign):
    word = list(p + q)
    for i in (1, 0, 2, 1):
        crossing(word, i, sign)
    return tuple(word[:2]), tuple(word[2:])


def full_twist(pair, sign):
    word = list(pair)
    crossing(word, 0, sign)
    crossing(word, 0, sign)
    return tuple(word)


def clasp(p, end):
    word = list(p + end[::-1])
    crossing(word, 1, 1)
    crossing(word, 1, 1)
    return word[0] == word[1] and word[2] == word[3]


def check_micro():
    packets = list(product(involutions, repeat=2))
    count = 0
    for p in packets:
        assert full_twist(p, 1) == pair_action(p, mul[p[0]][p[1]])
        assert full_twist(full_twist(p, 1), -1) == p
        for q in packets:
            qp = mul[q[0]][q[1]]
            pp = mul[p[0]][p[1]]
            assert two_cable(p, q, 1) == (q, pair_action(p, qp))
            assert two_cable(p, q, -1) == (pair_action(q, power(pp, -1)), p)
            assert mul[p[1]][p[0]] == power(pp, -1)
            count += 2
    return count


def check_clasp():
    answers = Counter()
    trials = 0
    for a, b in product(involutions, repeat=2):
        m = mul[a][b]
        for longitude in range(60):
            if conjugate(m, longitude) != m or m == one and longitude != one:
                continue
            end = pair_action((a, b), longitude)
            ok = clasp((a, b), end)
            trials += 1
            if ok:
                d, c = end
                r = mul[c][b]
                assert a == conjugate(b, c) and d == mul[power(r, 2)][c]
                assert m == power(r, 2)
                assert m == one or (m == power(longitude, -4) and
                                    conjugate(longitude, b) == power(longitude, -1))
                answers[m, longitude] += 1
    assert answers[one, one] == 15
    for m in range(60):
        if m == one:
            continue
        for l in range(60):
            expected = len(cyclic[m]) if power(l, -4) == m else 0
            assert answers[m, l] == expected
    return trials, sum(answers.values())


def check_torus():
    splits = {m: [(a, b) for a, b in product(involutions, repeat=2) if mul[a][b] == m]
              for m in three_cycles}
    controls = Counter()
    evaluated = 0
    for sign in [-1, 1]:
        for m, u in product(three_cycles, repeat=2):
            nominal = [m, u]
            origins = [0, 1]
            transport = [one, one]
            for _ in range(5):
                if sign == 1:
                    under, over = origins[0], nominal[1]
                else:
                    under, over = origins[1], power(nominal[0], -1)
                transport[under] = mul[transport[under]][over]
                crossing(nominal, 0, sign)
                origins.reverse()
            if nominal != [m, u]:
                continue
            assert origins == [1, 0]
            h = mul[transport[0]][transport[1]]
            longitude = mul[h][power(m, -5 * sign)]
            assert conjugate(m, longitude) == m
            for p in splits[m]:
                q = pair_action(p, transport[0])
                assert mul[q[0]][q[1]] == u
                ports = (p, q)
                for _ in range(5):
                    ports = two_cable(*ports, sign)
                exit_pair, other = ports
                assert other == q
                for _ in range(5):
                    exit_pair = full_twist(exit_pair, -sign)
                assert exit_pair == pair_action(p, longitude)
                assert clasp(p, exit_pair) == (m == power(longitude, -4))
                controls[sign] += clasp(p, exit_pair)
                evaluated += 1
    assert sorted(controls.values()) == [0, 360]
    return evaluated, controls


if __name__ == "__main__":
    blocks = check_micro()
    clasps, solutions = check_clasp()
    torus, colors = check_torus()
    print(f"{blocks} signed four-crossing blocks; {clasps} peripheral/clasp tests, "
          f"{solutions} extensions; {torus} explicit torus-pattern cable runs, "
          f"nonconstant counts {dict(colors)}")
