"""Compile arbitrary-width RUP tests with conditional axioms to a shared AND/OR circuit."""

from bounded_resolution_on_partial_permission_inputs import clean_rows
from monotone_predicates_in_two_use_signed_horn_regions import FALSE, TRUE, Monotone


class RupPool:
    """Each optional input activates one or more clauses. All other clauses are fixed."""

    def __init__(self, inputs, fixed, optional):
        self.logic = Monotone(inputs)
        fixed = clean_rows(fixed)
        self.available = [(tuple(sorted(row)), TRUE) for row in fixed]
        for signal, row in optional:
            if not 1 <= signal <= inputs:
                raise ValueError("optional clauses require a positive input wire")
            self.available.extend((tuple(sorted(clause)), signal) for clause in clean_rows([row]))

    def at(self, goal, extra):
        """One independent propagation run under the negation of the proposed clause."""
        if any(-x in goal for x in goal):
            return TRUE
        deck = self.available + list(extra)
        variables = sorted({abs(x) for clause, _ in deck for x in clause} | {abs(x) for x in goal})
        forced = {lit: TRUE if -lit in goal else FALSE for v in variables for lit in (v, -v)}
        logic = self.logic
        for _ in range(2*len(variables)):
            reasons = {lit: [wire] for lit, wire in forced.items()}
            for clause, enabled in deck:
                # All-but-one conjunctions use two linear passes with shared partial products.
                prefix = [enabled]
                for lit in clause:
                    prefix.append(logic.gate("and", prefix[-1], forced[-lit]))
                suffix = TRUE
                for i in reversed(range(len(clause))):
                    lit = clause[i]
                    reasons[lit].append(logic.gate("and", prefix[i], suffix))
                    suffix = logic.gate("and", forced[-lit], suffix)
            later = {lit: logic.fold("or", wires) for lit,wires in reasons.items()}
            if later == forced:
                break
            forced = later
        conflicts = [logic.gate("and", forced[v], forced[-v]) for v in variables]
        for clause, enabled in deck:
            conflicts.append(logic.fold("and", [enabled, *(forced[-lit] for lit in clause)]))
        return logic.fold("or", conflicts)

    def fixed_stream(self, clauses):
        """AND every step's validity, granting earlier additions as premises for its own test."""
        clauses = [tuple(row) for row in clauses]
        if not clauses or clauses[-1]:
            raise ValueError("a proposed refutation must end with the empty clause")
        earlier, checked = [], []
        for row in clauses:
            checked.append(self.at(row, earlier))
            earlier.append((row, TRUE))
        return self.logic.fold("and", checked)

    def closure(self, offered):
        """Accept when some order of valid additions from the offered pool reaches empty."""
        clauses = [tuple(sorted(c)) for c in clean_rows([*offered, ()])]
        flags = [FALSE]*len(clauses)
        for _ in clauses:
            earlier = list(zip(clauses, flags))
            later = [self.logic.gate("or", old, self.at(c, earlier)) for c,old in earlier]
            if later == flags:
                break
            flags = later
        return flags[clauses.index(())]
