"""Maximise the number of whole selector arms omitted without losing rank.

Every uncoloured selector is paid for by retaining both signs. If either arm
can be removed and an alternative costs two or more columns, the exact
rank test may need a branch. The witness does not require optimality.
"""
from itertools import product

from affine_projections_before_selecting_hidden_parity_defaults import (
    Span, bits, corner_list, links, multiply, parts, point, presentations,
    recover, unsplit, values,
)
from clause_transversals_from_signed_horn_region_queries import maximum_transversal
from safe_substitutions_before_guessing_hidden_parity_sites import Trial


class Omission:
    """The dependence matrix has one column per measured product."""

    def __init__(self, n, H):
        self.n = n
        self.H = H
        self.system = links(n, H)
        self.groups = {}
        rows = []
        for i, pair in self.system.items():
            for b, arm in enumerate(pair):
                self.groups[i, b] = tuple(range(len(rows), len(rows)+len(arm)))
                rows.extend(multiply(n, 2*i+1-b, p) for p in arm)
        span = Span(rows)
        self.rank = len(span.basis)
        self.dual = tuple(sum(1 << j for j, relation in enumerate(span.null)
                              if (relation >> col) & 1) for col in range(len(rows)))
        self.choices = {}
        self.defaults = {}
        for i, arms in self.system.items():
            if all(arms):
                self.choices[i] = [(i, b) for b in (0, 1) if self.independent([(i, b)])]
            else:
                self.defaults[i] = int(bool(arms[0]))
        self.branch = {
            i: [e for e in choices if len(self.groups[e]) >= 2]
            for i, choices in self.choices.items()
            if any(len(self.groups[e]) >= 2 for e in choices)
        }

    def independent(self, choices):
        cols = [self.dual[j] for arm in choices for j in self.groups[arm]]
        return len(Span(cols).basis) == len(cols)

    def best(self):
        """Defer every singleton choice until after the large groups."""
        best = []
        for proposal in product(*([None]+edges for edges in self.branch.values())):
            whole = [e for e in proposal if e is not None]
            if not self.independent(whole):
                continue
            fixed = dict(whole)
            colors = [[e for e in options if len(self.groups[e]) == 1]
                      for i, options in self.choices.items() if i not in fixed]
            chosen, _ = maximum_transversal(colors,
                                             lambda es: self.independent(whole+list(es)))
            rows = whole+list(chosen.values())
            if len(rows) > len(best):
                best = rows
        assert self.independent(best)
        return dict(best)

    def complete(self, drop, cap, log):
        assert all((i,b) in self.choices[i] for i,b in drop.items())
        assert self.independent(drop.items())
        keep = sorted(set(self.choices)-set(drop))
        log.update(rank=self.rank, large=len(self.branch),
                   both=keep, omitted=drop, cases=0)
        if len(keep) > cap:
            return "OPEN", None
        if not keep:
            word = sum(i*b for i,b in {**self.defaults,**drop}.items())
            assert all(word & s != v for s,v in self.H)
            return "YES",word
        # Charged selectors need real pins. Retain every available consequence.
        A = unsplit(self.n,self.system)
        labels = {1<<j:C for C in parts(self.system) for j in bits(C)}
        plan = Trial(self.n,self.H,self.system,labels,A if A.residue(1) else None,keep,log)
        return plan.finish()


def received(N, rows, large_cap, charge_cap, reports):
    """Try only eligible readings. OPEN includes greedy failure after propagation."""
    for chart in presentations(recover(N,rows)):
        H = corner_list(chart)
        if links(chart.chart.n,H) is None:
            continue
        task = Omission(chart.chart.n,H)
        if len(task.branch) > large_cap:
            continue
        log = {}
        ans,w = task.complete(task.best(), charge_cap, log)
        reports.append((ans,log))
        if ans == "YES":
            x = chart.lift(w)
            assert not values(rows,point(N,x))
            return ans,x
        if ans == "NO":
            return ans,None
    return "OPEN",None
