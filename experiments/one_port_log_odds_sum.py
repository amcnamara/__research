"""Exact native-ring control for the telescope of single-port conditional odds."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, prod

from interior_selector_marginal import A, IDENTITY, bridge, mul, private
from passive_clause_packet_controls import printed_rows, truths
from two_block_raw_spin_search import private_ports


BITS = (0, 1)


def add(a, b):
    return [[a[i][j]+b[i][j] for j in range(3)] for i in range(3)]


def trace(a):
    return sum(a[i][i] for i in range(3))


@lru_cache(None)
def packet(controls, probe=False):
    result = IDENTITY
    for c in controls:
        result = mul(result, mul(private(c, probe=probe), bridge(1, int(probe))))
    return result


@lru_cache(None)
def site(kind, vals, t):
    if kind == "pin":
        work = packet((int(t or not vals[0]),))
    elif kind == "gate":
        work = add(*(packet(printed_rows(t, g, vals)) for g in BITS))
    else:
        work = IDENTITY
    reward = add(packet((1,)), packet((t,)))
    return mul(work, reward)


@lru_cache(None)
def transition(kind, vals, previous, current):
    equality = packet((int(not previous or current), int(not current or previous)))
    return mul(equality, site(kind, vals, current))


def full_weight(raw, clauses, reverse):
    # A finite cycle of distinct work selectors. All selectors, rewards, gates and
    # microscopic spins are summed. The final probe carries the shifted bridge.
    sites = [("pin", (bit,)) for bit in raw]+[("gate", truths(c, raw)) for c in clauses]
    count = (isqrt(len(sites)-1)+1)**2
    sites += [("idle", ())]*(count-len(sites))
    total = 0
    for first in BITS:
        end = [mul(packet((int(not last or first), int(not first or last))),
                   packet((first,), probe=True)) for last in BITS]
        if reverse:
            # Right-to-left suffixes, with their leading selector still free.
            suffix = end
            for kind, vals in reversed(sites[1:]):
                suffix = [add(*(mul(transition(kind, vals, t, u), suffix[u]) for u in BITS))
                          for t in BITS]
            total += trace(mul(site(*sites[0], first), suffix[first]))
        else:
            # Left-to-right prefix matrices, ending at the indicated selector value.
            prefix = [[[0]*3 for _ in range(3)] for _ in BITS]
            prefix[first] = site(*sites[0], first)
            for kind, vals in sites[1:]:
                prefix = [add(*(mul(prefix[t], transition(kind, vals, t, u)) for t in BITS))
                          for u in BITS]
            total += sum(trace(mul(prefix[t], end[t])) for t in BITS)
    return total


def branch_checks(rows):
    one, owners = private_ports(rows, 1)
    copy_size = len(owners)+1
    clauses = one+[tuple(lit+copy_size if lit > 0 else lit-copy_size for lit in clause)
                   for clause in one]
    ports = tuple(range(1, copy_size))
    words = tuple(product(BITS, repeat=2*copy_size))
    all_mass = {raw: full_weight(raw, clauses, False) for raw in words}
    limit = F(A+1, A)**16
    pins_checked = 0
    for bit in ports:
        # One raw pin plus at most three gates, each with at most five private controls.
        assert 1+5*sum(any(abs(lit) == bit+1 for lit in c) for c in clauses) <= 16
        others = tuple(i for i in range(2*copy_size) if i != bit)
        for pattern in product((-1, 0, 1), repeat=len(others)):
            sums = [0, 0]
            for raw, mass in all_mass.items():
                if all(p == -1 or raw[i] == p for i, p in zip(others, pattern)):
                    sums[raw[bit]] += mass
            odds = F(sums[1], sums[0])
            assert 1/limit <= odds <= limit
            pins_checked += 1

    # A separate right-to-left contraction for each fully clamped array on the path.
    path = [tuple(int(i < j) for i in range(len(ports))) for j in range(len(ports)+1)]
    z = [sum(full_weight(raw, clauses, True) for raw in words if raw[1:copy_size] == p)
         for p in path]
    assert all(u != v for u, v in zip(z, z[1:]))
    odds_path = []
    for j, bit in enumerate(ports):
        # Only the *other* first-copy ports are clamped, with all second-copy bits
        # and both central registers free. Read the ordinary yes/no event at bit.
        allowed = [raw for raw in words if all(i == j or raw[v] == path[j][i]
                                               for i, v in enumerate(ports))]
        probability = F(sum(all_mass[r] for r in allowed if r[bit]), sum(all_mass[r] for r in allowed))
        assert probability == F(z[j+1], z[j]+z[j+1])
        odds_path.append(probability/(1-probability))
    assert prod(odds_path) == F(z[-1], z[0])
    return len(words), len(z), len(odds_path), pins_checked


def contrast_certificate():
    pair_limit = F(A+1, A)
    for c, d, u, v in product(BITS, BITS, range(3), range(3)):
        ratio = F(private(c)[u][v], private(d)[u][v])
        assert 1/pair_limit <= ratio <= pair_limit
    lam_upper, zeta = F(1, 2**96), F(1, 6400)
    passive = F(101, 100)*(1+zeta)*(1+lam_upper)**2
    assert passive**32 < 2 and passive/2 < F(51, 100)
    assert 4*F(101, 100)*(1+zeta) < F(41, 10) and F(41, 10)/2**96 < F(1, 2**93)
    assert F(21504, 8*28) == 96
    assert 2*F(101, 100)*(1+zeta)/8 < F(26, 100)
    assert 2*F(51, 100)**2 < 1 and 2*F(51, 100)**4 <= F(1, 4)
    # D = (L/N) E[log2 odds] - 1 - (v/N)log2 lambda equals the normalized
    # shifted endpoint contrast. YES >= -1/16 and NO <= -1/2.
    midpoint, accuracy = -F(9, 32), F(1, 8)
    assert -F(1, 2)+accuracy < midpoint < -F(1, 16)-accuracy
    # Inverse energy stays a fixed constant at fixed compiler parameters.
    # A quadratic number of indices differs from using that many Bernoulli bit
    # samples: two tiny probabilities can have negligible statistical separation.
    bound = 32
    p = F(1, 2**bound)
    assert 2*p/(1-2*p) > 2*p/(1-p)
    assert bound**2*p < F(1, 1000)  # product-law TV upper bound by coupling
    # Coefficients in E[H_X^2]-(E[H_X])^2, with X geometric failures.
    # Their sum gives Var(H_X) = sum_{k>=1} (1-p)^k/k^2.
    harmonic = F(0)
    for n in range(1, 65):
        next_harmonic = harmonic+F(1, n)
        square_coeff = sum(F(1, k*(n-k)) for k in range(1, n))
        assert next_harmonic**2-harmonic**2-square_coeff == F(1, n**2)
        harmonic = next_harmonic


if __name__ == "__main__":
    contrast_certificate()
    totals = [branch_checks(rows) for rows in (((1,), (1,)), ((1,), (-1,)))]
    words, clamped, conditional, pins = map(sum, zip(*totals))
    print(f"Verified {words} full physical raw weights, {clamped} clamped partitions, "
          f"{conditional} one-free-port marginal identities, two telescopes and {pins} finite-energy pin tests.")
    print("Verified the shifted contrast, 36 microscopic factor ratios and 64 harmonic variance coefficients.")
