"""Construct and check the raw-port weight for the short SAT decision window."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product

from one_port_log_odds_sum import full_weight
from short_port_log_odds_window import port_window, selector_count
from two_block_raw_spin_search import private_ports


@dataclass(frozen=True)
class PortPrior:
    field: int
    violation_weight: Fraction
    ports: tuple
    outside: tuple
    read_port: int

    def weight(self, raw):
        selected = [raw[i] for i in self.ports]
        violations = sum(raw[i] != bit for i, bit in self.outside)
        violations += sum(x < y for x, y in zip(selected, selected[1:]))
        if violations and not self.violation_weight:
            return 0
        return self.field ** sum(selected) * self.violation_weight ** violations


def port_prior(window, penalty, *, positive=False):
    """Return a prior and a zero-based readout site for a port_window result."""
    if not 0 < penalty < 1:
        raise ValueError("the violation penalty must be strictly between zero and one")
    penalty = Fraction(penalty)
    cold = window["cold_ports"]
    ports = tuple(p - 1 for p in window["flips"])
    selected = set(ports)
    if (not ports or len(selected) != len(ports)
            or any(p < 0 or p >= len(cold) or cold[p] != 0 for p in ports)):
        raise ValueError("the window must list distinct ports initially pinned to zero")
    power = penalty.denominator**15 // penalty.numerator**15
    exponent = (power.bit_length() - 1) // 16
    outside = tuple((i, bit) for i, bit in enumerate(cold) if i not in selected)
    violation_weight = (penalty**4 / 2)**len(cold) if positive else Fraction(0)
    return PortPrior(1 << exponent, violation_weight, ports, outside,
                     ports[(len(ports) - 1) // 128])


def prefix_masses(masses, window, prior):
    word = window["cold_ports"].copy()
    result = [masses[tuple(word)]]
    for j, site in enumerate(prior.ports, 1):
        word[site] = 1
        result.append(prior.field**j * masses[tuple(word)])
    return result


def check_raw_factors():
    checks = 0
    penalty = Fraction(2, 13)
    for length in range(1, 7):
        words = list(product((0, 1), repeat=length))
        for order in permutations(range(length), min(3, length)):
            for outside_bit in (0, 1):
                cold = [0 if i in order else outside_bit for i in range(length)]
                window = {"cold_ports": cold, "flips": [i+1 for i in order]}
                hard = port_prior(window, penalty)
                soft = port_prior(window, penalty, positive=True)
                # Positive, inhomogeneous masses with all adjacent odds in
                # [penalty^2, penalty^-2], including masks off the path.
                masses = {w: 2**sum(w) * (1 + sum(w)) for w in words}
                path = prefix_masses(masses, window, hard)
                weights = [masses[w] * hard.weight(w) for w in words]
                assert sum(weights) == sum(path)
                assert sum(v for w, v in zip(words, weights) if w[hard.read_port]) == sum(path[1:])
                leakage = sum(masses[w]*soft.weight(w) for w in words if not hard.weight(w))
                assert leakage <= penalty**length * path[0]
                checks += len(words)
    return checks


def check_decision_bounds():
    kappa = 256
    penalty = Fraction(1, 2**kappa)
    lengths = (1, 31, 128, 129, 257, 512)
    for k in lengths:
        window = {"cold_ports": [0]*k, "flips": list(range(1, k+1))}
        prior = port_prior(window, penalty)
        h = prior.read_port + 1
        assert h == (k+127)//128 and prior.field == 2**(15*kappa//16)
        u = 4*penalty*prior.field
        assert u <= Fraction(1, 2**(kappa//32))
        # Saturate every NO bound, which attains the finite geometric tail.
        no = [u**j for j in range(k+1)]
        assert sum(no[h:]) <= u**h * sum(no)
        # On YES, maximize all early upward ratios and use the smallest final
        # mass allowed by the endpoint theorem. This bounds every legal path.
        early_bound = sum((prior.field / penalty**2)**j for j in range(h))
        endpoint = Fraction(prior.field, 2**(113*kappa//128))**k
        assert early_bound <= h*endpoint*Fraction(1, 2**(kappa*k//64))
    return len(lengths)


def check_microscopic_prior():
    rows = [(1, 2, 3)]
    generated = port_window(rows, selector_count(rows), 39_000_000)
    one, _ = private_ports(rows, 3)
    clauses = one + [tuple(x+6 if x > 0 else x-6 for x in row) for row in one]
    forward = {}
    reverse = {}
    for ports in product((0, 1), repeat=3):
        forward[ports] = reverse[ports] = 0
        for free in product((0, 1), repeat=9):
            raw = free[:3] + ports + free[3:]
            forward[ports] += full_weight(raw, clauses, False)
            reverse[ports] += full_weight(raw, clauses, True)
    assert forward == reverse
    for window in (generated, {"cold_ports": [0, 0, 0], "flips": [3, 1, 2]}):
        prior = port_prior(window, Fraction(1, 8))
        path = prefix_masses(forward, window, prior)
        weighted = {w: mass*prior.weight(w) for w, mass in reverse.items()}
        assert sum(weighted.values()) == sum(path)
        assert sum(m for w, m in weighted.items() if w[prior.read_port]) == sum(path[1:])
        soft = port_prior(window, Fraction(1, 8), positive=True)
        soft_weights = {w: mass * soft.weight(w) for w, mass in forward.items()}
        assert all(mass > 0 for mass in soft_weights.values())
        assert sum(soft_weights[w] for w in weighted if weighted[w]) == sum(path)
        leakage = sum(mass for w, mass in soft_weights.items() if not weighted[w])
        assert sum(soft_weights.values()) == sum(path) + leakage
    return 8*512


if __name__ == "__main__":
    print("Indexed raw-factor checks:", check_raw_factors())
    print("Exact boundary and tilted-tail fixtures:", check_decision_bounds())
    print("Full physical raw words checked in both transfer directions:", check_microscopic_prior())
