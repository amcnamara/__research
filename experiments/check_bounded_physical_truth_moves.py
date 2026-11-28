"""Check both directions of the bounded physical updates and their density margins."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random

from physical_truth_density_barrier import loss_curve
from physical_truth_star import choose_endpoint, shell_pair, star_step


def bounds():
    err = F(1, 10000)
    low, top = F(999, 2000), F(1001, 2000)
    shell = F(1539, 2000)
    assert shell-low == F(27, 100)
    assert 1-shell+F(1, 100000) < F(27, 100)
    assert loss_curve(low)-err > F(12482, 100000)
    assert loss_curve(shell-F(1, 100000))+err < F(12417, 100000)
    assert loss_curve(shell)-err > F(12, 100)
    def two(p):
        return (9*(1-p)**3+21*p*p*(1-p))/10
    def three(p):
        return (9*p*(1-p)**2+p**3)/10
    assert two(low)+3*err+F(8, 5)*(three(low)+err)+err < F(576, 1000)
    assert two(shell)-3*err+F(3, 2)*(three(shell)-err) > F(420, 1000)
    assert F(1, 1000)+F(36, 1200)+F(156, 1000)-356*F(65, 100000) < -F(1, 25)
    for n in range(100000, 102000):
        assert int(shell*n)-((999*n+1999)//2000) <= int(F(27, 100)*n)
        assert n-int(shell*n) <= int(F(27, 100)*n)
        assert low*n <= ((999*n+1999)//2000) <= int(top*n)


class Tape:
    def __init__(self, choices):
        self.choices = choices

    def sample(self, values, count):
        assert len(self.choices) == count and set(self.choices) <= set(values)
        return self.choices

    def getrandbits(self, width):
        assert 0 <= self.choices < 1 << width
        return self.choices


def finite_actions(n, center):
    band, shell, radius = (1, 2), 4, 3
    variables = tuple(range(1, n+1))
    weights = [1+(7*w+5)%31 for w in range(1 << n)]
    flows = Counter()
    for w in range(1 << n):
        differing = [1 << j for j in range(n) if (w ^ center) >> j & 1]
        i = n-len(differing)
        if band[0] <= i <= band[1]:
            tapes = list(combinations(differing, shell-i))
        elif i == shell:
            tapes = range(1 << shell)
        else:
            tapes = (None,)
        for choice in tapes:
            pair = shell_pair(w, center, variables, band, shell, radius, Tape(choice))
            if pair is None:
                continue
            left, right, f, g = pair
            assert w in (left, right) and (left ^ right).bit_count() <= radius
            destination = right if w == left else left
            accept = F(g*weights[right] if w == left else f*weights[left],
                       f*weights[left]+g*weights[right])
            flows[w, destination] += F(weights[w], len(tapes))*accept
    assert flows and all(flow == flows[b, a] for (a, b), flow in flows.items())
    return len(flows)


def physical_pairs():
    from check_affine_physical_xor_path import literal_syndrome_masses, scattered
    from xor_output_parity_path import ParityStage

    body, flat, pieces = scattered(edge_count=2)
    masses = literal_syndrome_masses(body, flat, pieces)
    stages = [ParityStage(body.stage, {(0, 1): w & 1, (1, 2): w >> 1}, 2) for w in range(4)]
    rng = Random(870)
    rows = draws = 0
    for word in (1, 2):
        pair = shell_pair(word, 3, (1, 2), (1, 1), 2, 1, rng)
        left, right, f, g = pair
        odds = F(g*masses[right], f*masses[left])
        assert masses[left]*odds/(1+odds) == F(masses[right], 4)/(1+odds)
        pick, stage = choose_endpoint(*pair, stages.__getitem__, rng)
        assert pick in (left, right) and stage is stages[pick]
        rows += 1
        draws += 1
    for w in (0, 1, 2, 3):
        pick, stage = star_step(w, 3, (1, 2), stages.__getitem__, rng, radius=1)
        assert (pick ^ w).bit_count() <= 1 and stage is stages[pick]
        draws += 1
    return rows, draws


if __name__ == "__main__":
    bounds()
    print("Detailed-balance flows on two signed cubes:", sum(finite_actions(n, 19) for n in (5, 7)))
    print("Microscopic shell ratios and exact endpoint choices:", physical_pairs())
