"""Symmetric named-window constraints for the two fifteen-site banks at fixed parity."""

import json
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb, lcm
from pathlib import Path


@cache
def character_sum(a, i):
    return sum((-1)**j * comb(i, j) * comb(15-i, a-j)
               for j in range(max(0, a+i-15), min(a, i)+1))


def normalized_row(a, b, i, j):
    left = character_sum(a, i)*character_sum(b, j)
    right = character_sum(a, j)*character_sum(b, i)
    return Fraction(left + right, 2 * comb(15, a)*comb(15, b))


def moment_table(p, order):
    cells = [(i, j) for i in range(16) for j in range(i, 16) if (i+j) % 2 == p]
    rows = [(a, b) for a in range(order+1) for b in range(a, order-a+1)]
    table = [[normalized_row(a,b,i,j) for i,j in cells] for a,b in rows]
    return cells, rows, table


@dataclass(frozen=True)
class WindowCertificate:
    p: int
    order: int
    primal: dict
    dual: dict

    @property
    def probability(self):
        return sum(weight for (i, _), weight in self.primal.items() if i <= 6)

    @property
    def sensitivity(self):
        """A window with TV error epsilon perturbs each nonconstant character by at most 2 epsilon."""
        return 2 * sum(abs(c) for key, c in self.dual.items() if key != (0, 0))

    def verify(self):
        cells, rows, table = moment_table(self.p, self.order)
        if not self.primal.keys() <= set(cells) or not self.dual.keys() <= set(rows):
            raise ValueError("certificate uses a forbidden cell or a character of excessive order")
        if any(q <= 0 for q in self.primal.values()):
            raise ValueError("cell masses must be positive")
        for key, values in zip(rows, table, strict=True):
            actual = sum(v * self.primal.get(cell, 0) for cell, v in zip(cells, values, strict=True))
            if actual != int(key == (0, 0)):
                raise ValueError("primal table breaks a named-site moment")
        for cell, column in zip(cells, zip(*table, strict=True), strict=True):
            majorant = sum(self.dual.get(key, 0) * v for key, v in zip(rows, column, strict=True))
            if majorant < int(cell[0] <= 6):
                raise ValueError("dual fails to bound passage on a legal atom")
        if self.dual.get((0, 0)) != self.probability:
            raise ValueError("the primal and dual values differ")


def calculated_certificate(p, order):
    """Regenerate an exact primal optimum and a matching polynomial majorant using Z3."""
    import z3

    cells, rows, values = moment_table(p, order)
    xs = [z3.Real(f"weight_{i}_{j}") for i, j in cells]
    lp = z3.Optimize()
    lp.add(*(x >= 0 for x in xs))
    for (a, b), row in zip(rows, values, strict=True):
        d = 2 * comb(15, a) * comb(15, b)
        lp.add(z3.Sum([int(v*d)*x for v, x in zip(row, xs, strict=True) if v]) ==
               (d if a+b == 0 else 0))
    objective = lp.maximize(z3.Sum([x for (i, _), x in zip(cells, xs, strict=True) if i <= 6]))
    if lp.check() != z3.sat:
        raise ArithmeticError("the finite marginal polytope should be feasible and bounded")
    optimum = objective.upper().as_fraction()
    model = lp.model()
    primal = {key: model.eval(x, model_completion=True).as_fraction() for key, x in zip(cells, xs, strict=True)}
    coefficients = [z3.Real(f"coefficient_{a}_{b}") for a, b in rows]
    ds = z3.SolverFor("QF_LRA")
    ds.add(coefficients[0] == z3.Q(optimum.numerator, optimum.denominator))
    for cell, column in zip(cells, zip(*values, strict=True), strict=True):
        # Clear all denominators at once, and impose complementary slackness on positive cells.
        d = lcm(*(v.denominator for v in column))
        value = z3.Sum([int(v*d)*c for v, c in zip(column, coefficients, strict=True) if v])
        target = d * (cell[0] <= 6)
        ds.add(value == target if primal[cell] else value >= target)
    if ds.check() != z3.sat:
        raise ArithmeticError("failed to recover the exact dual polynomial")
    model = ds.model()
    dual = {key: model.eval(c, model_completion=True).as_fraction()
            for key, c in zip(rows, coefficients, strict=True)}
    certificate = WindowCertificate(p, order, {k: v for k, v in primal.items() if v},
                                   {k: v for k, v in dual.items() if v})
    certificate.verify()
    return certificate


DATA = Path(__file__).with_name("parallel_sat_site_window_certificates.json")


def encoded(certificate):
    def records(table):
        return [[a, b, str(v)] for (a, b), v in sorted(table.items())]
    return dict(parity=certificate.p, order=certificate.order,
                primal=records(certificate.primal), dual=records(certificate.dual))


@cache
def load_certificate(p, order):
    for record in json.loads(DATA.read_text()):
        if (record["parity"], record["order"]) == (p, order):
            primal = {(i, j): Fraction(value) for i, j, value in record["primal"]}
            dual = {(a, b): Fraction(value) for a, b, value in record["dual"]}
            certificate = WindowCertificate(p, order, primal, dual)
            certificate.verify()
            return certificate
    raise ValueError("no archived certificate for this parity and order")


class LocalWindowWord:
    """Read the P11 clauses, requested measurements and incoming physical bits."""
    def __init__(self, printed, addresses, centers, physical, order):
        from coupling_disjoint_sat_stars_at_fixed_bundle_parities import MatchedFiberRepair
        from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
        from uniform_parity_prices_on_planted_parallel_sat_stars import received_four_sign_price

        self.native = LastCellNativeWords(printed)
        self.solver = MatchedFiberRepair(self.native, addresses, centers)
        self.cell = received_four_sign_price(self.solver, physical)
        if self.cell.unary_stars != 4 or self.cell.baseline or len(self.native.rows) != 11:
            raise ValueError("the calibrated passage table requires the four-contact P11 cell")
        incoming = self.solver.named.canonical(physical)
        self.pinned = incoming & self.solver.named.fiber.pinned
        block = self.solver.named.free[self.cell.constrained_group]
        p = ((incoming ^ self.cell.section) & block).bit_count() % 2
        self.certificate = load_certificate(p, order)

    def fill_counts(self, i, j, rng):
        """Sample uniformly on both bank slices, then use the attaining paired assignment."""
        from stratifying_uniform_parity_words_on_parallel_sat_stars import named_bank_slice
        if not 0 <= i <= 15 or not 0 <= j <= 15 or (i+j) % 2 != self.certificate.p:
            raise ValueError("bank counts must extend the incoming first parity")
        named = named_bank_slice(self.cell, i, j, rng)
        loss, full = self.native.complete(self.pinned | named)
        if loss != 5 * min(i, j):
            raise ArithmeticError("the named completion disagrees with its received star price")
        return loss, full

    def draw_table(self, table, rng):
        denominator = lcm(*(w.denominator for w in table.values()))
        rank = rng.randrange(denominator)
        for (i, j), w in table.items():
            count = int(w * denominator)
            if rank < count:
                if rng.randrange(2):
                    i, j = j, i
                return self.fill_counts(i, j, rng)
            rank -= count
        raise ArithmeticError("shell masses do not total one")

    def draw(self, rng):
        return self.draw_table(self.certificate.primal, rng)


if __name__ == "__main__":
    data = []
    for p in (0, 1):
        for order in (9, 10):
            cert = calculated_certificate(p, order)
            data.append(encoded(cert))
            print("parity, order, optimum, sensitivity, positive cells, nonzero coefficients",
                  p, order, cert.probability, cert.sensitivity, len(cert.primal), len(cert.dual), flush=True)
    DATA.write_text(json.dumps(data, separators=(",", ":")).replace("],[", "],\n[") + "\n")
