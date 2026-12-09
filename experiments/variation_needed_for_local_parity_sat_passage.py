"""Measure the largest ten-site total variation on the fixed-parity two-bank table."""

import json
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb, lcm
from pathlib import Path


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@cache
def local_counts(a, u, i):
    return choose(i, u)*choose(15-i, a-u)


def window_tables(cells, order=10):
    for a in range(order//2+1):
        b = order-a
        d = 2*comb(15,a)*comb(15,b)
        events = {}
        for u in range(a+1):
            for v in range(b+1):
                n = tuple(local_counts(a,u,i)*local_counts(b,v,j) + local_counts(a,u,j)*local_counts(b,v,i)
                          for i,j in cells)
                events[u,v] = (n, Fraction(comb(a,u)*comb(b,v), 2**order))
        yield (a,b), d, events


def peak_variation(table):
    cells = list(table)
    answer = Fraction()
    for _, d, events in window_tables(cells):
        total = Fraction()
        for counts, uniform in events.values():
            obs = sum(w*v for w,v in zip(table.values(), counts, strict=True))/d
            total += max(0, obs-uniform)
        answer = max(answer, total)
    return answer


def numerical_faces(p):
    """Use floating point only to propose support and tight constraints for exact reconstruction."""
    import numpy as np
    from scipy.optimize import linprog

    cells = [(i,j) for i in range(16) for j in range(i,16) if (i+j) % 2 == p]
    windows = list(window_tables(cells))
    n = len(cells)
    slack_count = sum(len(events) for _, _, events in windows)
    total = n + slack_count + 1
    rows, rhs, layout = [], [], []
    slack = n
    for split, d, events in windows:
        start = slack
        event_indices = {}
        for (u,v), (counts, uniform) in events.items():
            row = np.zeros(total)
            row[:n] = np.asarray(counts)/d
            row[slack] = -1
            event_indices[u,v] = len(rows)
            rows.append(row)
            rhs.append(float(uniform))
            slack += 1
        row = np.zeros(total)
        row[start:slack] = 1
        row[-1] = -1
        layout.append((split, event_indices, len(rows)))
        rows.append(row)
        rhs.append(0)
    row = np.zeros(total)
    row[:n] = [-(i <= 6) for i, _ in cells]
    rows.append(row)
    rhs.append(-2/3)
    normal = np.zeros(total)
    normal[:n] = 1
    objective = np.zeros(total)
    objective[-1] = 1
    run = linprog(objective, A_eq=[normal], b_eq=[1], A_ub=rows, b_ub=rhs, bounds=(0, None),
                  method="highs-ds", options={"dual_feasibility_tolerance": 1e-10,
                                              "primal_feasibility_tolerance": 1e-10})
    if not run.success:
        raise ArithmeticError(run.message)
    return cells, windows, layout, run


@dataclass(frozen=True)
class VariationWitness:
    parity: int
    table: dict
    split_weights: dict
    scores: dict
    constant: Fraction
    reward: Fraction

    def verify(self):
        cells = [(i,j) for i in range(16) for j in range(i,16) if (i+j) % 2 == self.parity]
        if not self.table.keys() <= set(cells) or any(x <= 0 for x in self.table.values()):
            raise ValueError("nonpositive mass or invalid parity shell")
        if sum(self.table.values()) != 1 or sum(q for (i, _), q in self.table.items() if i <= 6) < Fraction(2, 3):
            raise ValueError("the proposed true law does not attain two-thirds passage")
        window_data = list(window_tables(cells))
        splits = {split for split, _, _ in window_data}
        if not self.scores.keys() <= {split+event for split,_,data in window_data for event in data}:
            raise ValueError("a local score uses a nonexistent observation")
        if self.split_weights.keys() != splits or min(self.split_weights.values()) < 0:
            raise ValueError("invalid window weights")
        if sum(self.split_weights.values()) > 1 or self.reward < 0:
            raise ValueError("invalid test weight or negative passage reward")
        gain = [Fraction() for _ in cells]
        reference = Fraction()
        for (a,b), d, events in window_data:
            weight = self.split_weights[a,b]
            for (u,v), (counts, uniform) in events.items():
                value = self.scores.get((a,b,u,v), 0)
                if not 0 <= value <= weight:
                    raise ValueError("a local payoff exceeds its selected-window probability")
                reference += value * uniform
                for j, n in enumerate(counts):
                    gain[j] += Fraction(n, d) * value
        for (i, _), value in zip(cells, gain, strict=True):
            if value < self.constant + self.reward * (i <= 6):
                raise ValueError("local test does not pay for the passing physical atom")
        lower = self.constant + Fraction(2,3) * self.reward - reference
        if lower != peak_variation(self.table):
            raise ValueError("the exact local test and physical word law have different radii")
        return lower


def rational_solution(equations):
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix

    matrix, rhs = [], []
    for row, value in equations:
        scale = lcm(*(Fraction(q).denominator for q in [*row, value]))
        matrix.append([int(q*scale) for q in row])
        rhs.append([int(value*scale)])
    lhs = DomainMatrix.from_list(matrix, ZZ)
    num, den = lhs.solve_den(DomainMatrix.from_list(rhs, ZZ))
    return [Fraction(int(row[0]), int(den)) for row in num.to_list()]


def exact_witness(p):
    cells, windows, layout, run = numerical_faces(p)
    supported = [i for i in range(len(cells)) if run.x[i] > 1e-9]
    categories = {}
    variables = [split for split, _, _ in windows]
    for split, indices, weight_index in layout:
        weight = -run.ineqlin.marginals[weight_index]
        if weight <= 1e-9:
            raise ArithmeticError("expected each ten-site split to attain the computed radius")
        for event, index in indices.items():
            h = -run.ineqlin.marginals[index]
            if h < 1e-9:
                continue
            key = split + event
            if weight-h < 1e-9:
                categories[key] = split
            else:
                categories[key] = key
                variables.append(key)
    var_index = {k: i for i,k in enumerate(variables)}
    # Primal unknowns are supported cell masses and the radius, in that order.
    # Dual unknowns are the split weights, interior local scores, intercept and reward.
    primal_eq = [([1]*len(supported)+[0], 1),
                 ([int(cells[i][0] <= 6) for i in supported]+[0], Fraction(2,3))]
    dual_eq = [([int(len(v) == 2) for v in variables]+[0,0], 1)]
    scores_on_cells = [[Fraction() for _ in variables] for _ in cells]
    for split, d, events in windows:
        whole = [Fraction() for _ in supported]
        reference_mass = Fraction()
        for event, (counts, reference) in events.items():
            key = split + event
            if key not in categories:
                continue
            probs = [Fraction(n,d) for n in counts]
            active = [probs[i] for i in supported]
            variable = categories[key]
            if variable == split:
                whole = [x+y for x,y in zip(whole, active, strict=True)]
                reference_mass += reference
            else:
                primal_eq.append((active+[0], reference))
            index = var_index[variable]
            for row, prob in zip(scores_on_cells, probs, strict=True):
                row[index] += prob
        primal_eq.append((whole+[-1], reference_mass))
    for i in supported:
        dual_eq.append((scores_on_cells[i]+[-1, -int(cells[i][0] <= 6)], 0))
    primal = rational_solution(primal_eq)
    dual = rational_solution(dual_eq)
    q = {cells[i]: x for i,x in zip(supported, primal[:-1], strict=True) if x}
    lam = {split: dual[var_index[split]] for split, _, _ in windows}
    scores = {key: dual[var_index[var]] for key,var in categories.items()}
    witness = VariationWitness(p, q, lam, scores, dual[-2], dual[-1])
    if witness.verify() != primal[-1]:
        raise ArithmeticError("the solved radius does not equal the verified one")
    return witness


DATA = Path(__file__).with_name("parallel_sat_local_variation_certificates.json")


def encode(w):
    def records(table):
        return [[*key, str(value)] for key,value in sorted(table.items())]
    return dict(parity=w.parity, table=records(w.table), split_weights=records(w.split_weights),
                scores=records(w.scores), constant=str(w.constant), reward=str(w.reward))


@cache
def load_variation(p):
    record = next(r for r in json.loads(DATA.read_text()) if r["parity"] == p)
    def decode(name):
        return {tuple(row[:-1]): Fraction(row[-1]) for row in record[name]}
    witness = VariationWitness(p, decode("table"), decode("split_weights"), decode("scores"),
                               Fraction(record["constant"]), Fraction(record["reward"]))
    witness.verify()
    return witness


def ten_site_observation(reader, witness, read, rng):
    """Read exactly ten named first-shore bits of a new word; all addresses are chosen first."""
    if reader.certificate.p != witness.parity:
        raise ValueError("a local test must match its actual first parity")
    d = lcm(*(w.denominator for w in witness.split_weights.values()))
    selector = rng.randrange(d)
    for split, weight in witness.split_weights.items():
        count = int(weight*d)
        if selector < count:
            break
        selector -= count
    else:
        raise ArithmeticError("the local observer requires normalized split probabilities")
    banks = [reader.cell.bijection[:15], reader.cell.bijection[15:]]
    if rng.randrange(2):
        banks.reverse()
    chosen = [rng.sample(bank, size) for bank, size in zip(banks, split, strict=True)]
    seen = []
    for group in chosen:
        total = 0
        for i, _, _ in group:
            name = reader.native.mapping[reader.native.sites[i]]
            physical = read(abs(name))
            total += 1 ^ physical ^ int(name < 0) ^ (reader.cell.section >> i & 1)
        seen.append(total)
    probability = witness.scores.get((*split, *seen), Fraction()) / weight
    return rng.randrange(probability.denominator) < probability.numerator


if __name__ == "__main__":
    data = []
    for p in (0,1):
        witness = exact_witness(p)
        radius = witness.verify()
        print("parity, exact radius, decimal, physical count atoms", p, radius,
              float(radius), len(witness.table), flush=True)
        data.append(encode(witness))
    DATA.write_text(json.dumps(data, separators=(",", ":")).replace("],[", "],\n[") + "\n")
