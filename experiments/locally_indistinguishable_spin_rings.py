"""Finite coset thresholds on a tripartite degree-six parity-check template."""

from itertools import combinations
from random import Random


def compiled_rows():
    return [(a, 3+b, 6+(a+b+s)%3) for a in range(3) for b in range(3) for s in range(2)]


def run():
    checks = compiled_rows()
    m = len(checks)
    assert all(sum(v in row for row in checks) == 6 for v in range(9))
    code = {sum(((sum((x >> v) & 1 for v in row) % 2) << j) for j, row in enumerate(checks))
            for x in range(1 << 9)}
    rng = Random(2949)
    offset = max((rng.randrange(1 << m) for _ in range(256)),
                 key=lambda y: min((y ^ c).bit_count() for c in code))
    distance = min((offset ^ c).bit_count() for c in code)
    assert distance >= 3
    others = {offset ^ c for c in code}
    dstar = low = 0
    for size in range(1, m+1):
        for subset in combinations(range(m), size):
            mask = sum(1 << j for j in subset)
            if (mask & offset).bit_count() % 2 and all((mask & c).bit_count() % 2 == 0 for c in code):
                dstar = size
                break
        if dstar:
            break
        for subset in combinations(range(m), size):
            mask = sum(1 << j for j in subset)
            left = sorted(c & mask for c in code)
            right = sorted(c & mask for c in others)
            assert left == right
            low += 1
    cnf = 0
    for _ in range(64):
        y = rng.choice(tuple(sorted(code.union(others))))
        x = rng.randrange(512)
        failed = direct = 0
        for j, row in enumerate(checks):
            bits = tuple((x >> v) & 1 for v in row)
            rhs = y >> j & 1
            failed += int(sum(bits) % 2 != rhs)
            for a in range(2):
                for b in range(2):
                    direct += bits == (a, b, 1 ^ rhs ^ a ^ b)
        assert failed == direct
        cnf += 1
    return len(code), distance, dstar, low, cnf


if __name__ == '__main__':
    size, distance, dstar, low, cnf = run()
    print(f"{size}-word cosets at distance {distance}, first distinguishing parity at degree "
          f"{dstar}; {low} identical projected multisets and {cnf} exact 3-CNF violation counts.")
