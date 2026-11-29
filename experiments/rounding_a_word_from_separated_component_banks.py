"""Decode a supplied amplified word using the same common bank for all sites of one component."""

from collections import defaultdict
from fractions import Fraction

from high_girth_tables_for_balanced_pivot_sources import demand_price, optimal_word


class BankWordDecoder:
    def __init__(self, layout, lifted):
        self.layout = layout
        used = {abs(v) for _, a, b in layout.rows for v in (a, b)}
        if any(lifted.get(v) not in (0, 1) for v in used):
            raise ValueError("every used exterior copy needs its assigned bit")
        self.lifted = lifted
        self.component_pins, self.site_pins = {}, {}
        self.at_component, self.at_site = defaultdict(set), defaultdict(set)
        for p, rows in layout.stars.items():
            for c, _, a, b in rows:
                self.at_component[c].add(p)
                self.at_site[abs(a)].add(p)
                self.at_site[abs(b)].add(p)

    def false_rate(self, lit, bank):
        v = abs(lit)
        choices = (self.site_pins[v],) if v in self.site_pins else range(self.layout.copies)
        false = sum(self.lifted.get(self.layout.site(v, bank, j), 0) == (lit < 0) for j in choices)
        return Fraction(false, len(choices))

    def critical_rate(self, component, a, b):
        banks = ((self.component_pins[component],) if component in self.component_pins
                 else range(self.layout.banks))
        return sum(self.false_rate(a, bank)*self.false_rate(b, bank) for bank in banks)/len(banks)

    def price(self, pivots):
        total = Fraction()
        for p in pivots:
            rates = [self.critical_rate(c, a, b) for c, _, a, b in self.layout.stars[p]]
            total += demand_price(rates)
        return total

    def fix(self, pins, index, choices, pivots):
        def conditional(value):
            pins[index] = value
            return self.price(pivots)
        pins[index] = min(choices, key=conditional)

    def recover(self):
        self.component_pins.clear()
        self.site_pins.clear()
        expected = self.price(self.layout.stars)
        for c, pivots in sorted(self.at_component.items()):
            self.fix(self.component_pins, c, range(self.layout.banks), pivots)
        for v, pivots in sorted(self.at_site.items()):
            self.fix(self.site_pins, v, range(self.layout.copies), pivots)
        exterior = {v: self.lifted.get(self.layout.site(v, self.component_pins[c], self.site_pins[v]), 0)
                    for c, sites in self.layout.model.sites.items() for v in sites}
        raw = optimal_word(self.layout.model.rows, exterior)
        failures = sum(not any(raw[abs(v)] == (v > 0) for v in row) for row in self.layout.model.rows)
        if failures > expected:
            raise ArithmeticError("complete old word exceeded its starting conditional expectation")
        return raw, failures, expected
