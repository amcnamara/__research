"""Exact adaptive costs under nonuniform sign laws, including two hostile controls."""
from fractions import Fraction as F
from itertools import product


def run(x, hidden=None, cap=3):
    """Count guesses only until the first correct one, deduplicated in order."""
    read, guesses = [], []

    def sign(i):
        if len(set(read)) == cap and i not in read:
            raise OverflowError
        read.append(i)
        return x >> i & 1

    class Found(Exception):
        pass

    def test(t):
        guesses.append(t)
        if t == hidden:
            raise Found

    try:
        a = sign(0)
        test(2*a)
        if a:
            b = sign(1)
            assert sign(0) == a
            test(2*a)
            test(b+4)
            if b:
                c = sign(2)
                test(2*c+1)
                test(6)
        for t in ([1, 2, 4] if a else [0, 3]):
            test(t)
    except Found:
        assert hidden is not None
    except OverflowError:
        pass
    return tuple((i, x >> i & 1) for i in read), guesses


def audit():
    n = 8
    ref = [F(1, n)]*n
    # The first two factors give distinct prefix likelihoods. A third
    # read changes the actual price depending on the reached prefix.
    law = [[F(2+(1 if y == x else -1), n+2) for x in range(n)] for y in range(n)]
    assert all(sum(row) == 1 for row in law)
    for cap in (0, 1, 2, 3):
        leaves = {}
        for x in range(n):
            path, tries = run(x, cap=cap)
            if path not in leaves:
                leaves[path] = [set(), tries]
            assert leaves[path][1] == tries
            leaves[path][0].add(x)
        upper, lower = {}, {}
        for path, (sites, _) in leaves.items():
            assert sites == {x for x in range(n) if all(x >> i & 1 == z for i, z in path)}
            d = len(set(i for i, _ in path))
            assert d <= cap
            ratios = [sum(row[x] for x in sites)/sum(ref[x] for x in sites) for row in law]
            upper[d] = max(upper.get(d, 1), *ratios)
            lower[d] = min(lower.get(d, 1), *ratios)
        found = guesses = bound = stopped_floor = 0
        for x in range(n):
            path, tries = run(x, cap=cap)
            h = len(set(i for i, _ in path))
            d = len(set(tries))
            bound += ref[x]*upper[h]*d/n
            stopped_floor += ref[x]*lower[h]*d*(2*n+1-d)/(2*n)
            for t in range(n):
                p = law[t][x]/n
                trace, real = run(x, t, cap)
                assert tries[:len(real)] == real and path[:len(trace)] == trace
                assert (t in real) == (t in tries)
                found += p*(t in real)
                guesses += p*len(set(real))
        assert found <= bound and guesses >= stopped_floor
        assert found <= 2*max(upper.values())*guesses/((n+1)*min(lower.values()))
        print("distinct cap", cap, "leaves", len(leaves), "success", found,
              "reference upper", bound, "real guesses", guesses, "floor", stopped_floor)


def traps():
    for n in (2, 16, 128):
        # One uninformative transcript, all n distinct guesses.
        prices = [min(t+1, n) for t in range(n)]
        assert 2*sum(prices) == n*(n+1)
        assert F(sum(prices), n*n) < 1
        # Just an upper likelihood bound of two. A positive reply occurs
        # exactly for target zero, where the sole guess is made.
        half = F(1, 2)
        for t, s in product(range(n), (0, 1)):
            assert ((t == 0) == bool(s)) <= 2*half
        assert F(2, n)*half == F(1, n)
        print("all targets", n, "incorrect stopped upper", F(sum(prices), n*n),
              "one-sided success and real guesses", F(1, n))


if __name__ == "__main__":
    traps()
    audit()
