"""Finite probe histories, native readout and pure-state truncated products."""
from fractions import Fraction as F
from itertools import product
from math import log2


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def read(axis, state):
    mean = dot(axis, state)
    for sign in (-1, 1):
        mass = (1 + sign * mean) * F(1, 2)
        if mass:
            yield sign, mass, tuple(sign*x for x in axis)


def native_loss(triples, axes, state):
    def mono_mass(triple, pos, state, literal):
        if pos == 3:
            return 1
        i, flip = triple[pos]
        return sum(p * mono_mass(triple, pos+1, new, literal)
                   for s, p, new in read(axes[i], state) if s*flip == literal)
    return sum(mono_mass(e, 0, state, s) for e in triples for s in (-1, 1)) / len(triples)


def check_sweep(axes, triples, schedule, coefficient):
    n = len(axes)
    replay = loss = final_tests = F(0)
    paths = 0

    def visit(signs, mass, state):
        nonlocal paths, replay, loss, final_tests
        if len(signs) < len(schedule):
            for sign, weight, new in read(axes[schedule[len(signs)]], state):
                visit(signs + (sign,), mass * weight, new)
            return
        # One independent, uniformly chosen record per site. Its conditional mean is empirical.
        means = [F(sum(s for s, j in zip(signs, schedule) if j == i), schedule.count(i))
                 for i in range(n)]
        expected = F(0)
        for triple in triples:
            x, y, z = [a * means[i] for i, a in triple]
            expected += (1+x*y+x*z+y*z) * F(1, 4*len(triples))
        reread = sum(1-sign*dot(axes[i], state) for i, sign in zip(schedule, signs)) / (2*len(schedule))
        end = native_loss(triples, axes, state)
        assert expected <= end + coefficient * reread
        loss += mass * expected
        replay += mass * reread
        final_tests += mass * end
        paths += 1

    visit((), F(1), (F(0), F(0)))
    assert final_tests == native_loss(triples, axes, (F(0), F(0)))
    assert loss <= final_tests + coefficient * replay
    return paths


def h2(p):
    if p in (0, 1):
        return 0.0
    return -float(p)*log2(p) - float(1-p)*log2(1-p)


def random_axes(axes, count):
    size = len(axes)
    start = (F(0), F(0))
    by_age = [F(0)] * count
    entropy = 0.0
    leaves = 0

    def loop(history, mass, state, surprisal):
        nonlocal entropy, leaves
        if len(history) == count:
            for j, (i, sign) in enumerate(history):
                by_age[count-1-j] += mass * (1-sign*dot(axes[i], state)) / 2
            entropy += float(mass) * surprisal
            leaves += 1
            return
        for i, axis in enumerate(axes):
            for s, p, new in read(axis, state):
                loop(history+((i, s),), mass*p/size, new, surprisal-log2(p))

    loop((), F(1), start, 0.0)
    # Uniform averaged dephasing projects a Bloch vector onto each chosen axis.
    vectors = list(axes)
    for age in range(count):
        expect = (1 - sum(dot(a, v) for a, v in zip(axes, vectors)) / F(size)) / 2
        assert by_age[age] == expect
        vectors = [tuple(sum(a[j]*dot(a, v) for a in axes)/F(size) for j in (0, 1))
                   for v in vectors]
    replay = sum(by_age)/count
    assert entropy/count <= 1/count + h2(replay) + 1e-12
    if size == 2 and dot(*axes) == 0:
        assert replay == F(1, 2) - (1 - F(1, 2**count)) / count
        assert abs(entropy - (count+1)/2) < 1e-10
    return leaves


def truncated_cube(n, k):
    masks = [s for s in range(1 << n) if s.bit_count() <= k]
    slots = {s: j for j, s in enumerate(masks)}
    flips = [[slots.get(s ^ (1 << i), j) for j, s in enumerate(masks)] for i in range(n)]
    for flip in flips:
        assert all(flip[flip[j]] == j for j in range(len(masks)))
    assert any(f[g[j]] != g[f[j]] for f in flips for g in flips for j in range(len(masks)))
    checked = 0
    for probes in product(range(n), repeat=k):
        for outcomes in product((-1, 1), repeat=k):
            vector = [int(s == 0) for s in masks]
            for i, sign in zip(probes, outcomes):
                vector = [a+sign*vector[b] for a, b in zip(vector, flips[i])]
            mass = F(sum(a*a for a in vector), 4**k)
            targets = dict(zip(probes, outcomes))
            consistent = all(targets[i] == s for i, s in zip(probes, outcomes))
            assert mass == (F(1, 2**len(targets)) if consistent else 0)
            checked += 1
    return checked


def paired_sources():
    # The base has a clause excluding each of the eight words on three sites.
    formulas = [[], []]
    for polarity in product(range(2), repeat=3):
        for sheet in range(2):
            for idx, clauses in enumerate(formulas):
                ports = []
                for i in range(3):
                    copied = sheet if idx == 0 else sheet ^ polarity[i] ^ int(i == 0)
                    ports.append((2*i+copied, polarity[i]))
                clauses.append(ports)
    minima = []
    for clauses in formulas:
        minima.append(min(sum(not any(word[i] ^ flip for i, flip in clause)
                              for clause in clauses) for word in product(range(2), repeat=6)))
    assert minima == [2, 0]
    assert [[a for _, a in c] for c in formulas[0]] == [[a for _, a in c] for c in formulas[1]]
    assert sorted(i for c in formulas[0] for i, _ in c) == sorted(i for c in formulas[1] for i, _ in c)
    return len(formulas[0])


if __name__ == '__main__':
    x, z, tilt = (F(1), F(0)), (F(0), F(1)), (F(3, 5), F(4, 5))
    native = [((0, 1), (1, 1), (2, -1)), ((3, 1), (4, -1), (5, 1))]
    sweep = check_sweep((x,x,x,z,z,z), native, (0,3,1,4,2,5), 3)
    sweep += check_sweep((x,z,tilt,z,x,tilt), native, (0,3,1,4,2,5), 12)
    histories = sum(random_axes(a, 4) for a in ((x,z), (x,tilt), (x,z,tilt)))
    print(f"{histories} random probe records, {sweep} balanced sweep records,"
          f" {truncated_cube(5, 3)} truncated-space tests, {paired_sources()} paired-cover clauses passed")
