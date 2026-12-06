"""Construct ordinary SAT words by matching autarkies, singular resolution and decreasing deficiency."""

from collections import Counter, deque

from matched_components_at_the_clause_cutoff import maximum_matching


def normalize(rows):
    clean = set()
    for row in rows:
        literals = frozenset(row)
        if 0 in literals:
            raise ValueError("zero is not a literal")
        if not any(-lit in literals for lit in literals):
            clean.add(tuple(sorted(literals, key=abs)))
    return tuple(sorted(clean))


def residual(rows, literal):
    return [(i, tuple(v for v in row if v != -literal))
            for i, row in enumerate(rows) if literal not in row]


def matching_core(rows):
    scopes = {i: tuple(map(abs, row)) for i, row in enumerate(rows)}
    match, owner = maximum_matching(scopes, scopes)
    exposed = set(scopes) - set(match)
    reached = set(exposed)
    queue = deque(exposed)
    seen = set()
    while queue:
        i = queue.popleft()
        for v in scopes[i]:
            if v in seen:
                continue
            seen.add(v)
            j = owner[v]
            if j not in reached:
                reached.add(j)
                queue.append(j)
    fixed = {v: int(v in rows[i]) for i, v in match.items() if i not in reached}
    return len(exposed), reached, fixed


def satisfy_one_defect(rows):
    """Construct a model of a satisfiable surplus-one restriction using one pinned site."""
    for literal in sorted({lit for row in rows for lit in row}):
        rest = tuple(row for _, row in residual(rows, literal))
        k, _, fixed = matching_core(rest)
        if not k:
            fixed[abs(literal)] = int(literal > 0)
            return fixed
    raise ArithmeticError("the tight unate-free, singular-free restriction has no one-site service")


def restore_word(model, history, variables):
    word = dict(model)
    for fixed, literal, tail in reversed(history):
        if fixed is not None:
            word.update(fixed)
        else:
            already = any(word.get(abs(lit), 0) ^ (lit < 0) for lit in tail)
            word[abs(literal)] = int(literal > 0) ^ already
    return {v: word.get(v, 0) for v in variables}


def deficiency_word(rows, *, limit=None, counts=None):
    """Return a model or None. Raise ValueError before exponential work above a supplied limit."""
    original = tuple(map(tuple, rows))
    variables = {abs(lit) for row in original for lit in row}
    start = normalize(original)
    initial, _, _ = matching_core(start)
    if limit is not None and initial > limit:
        raise ValueError("the normalized ordinary maximum deficiency exceeds the supplied limit")
    log = Counter() if counts is None else counts
    stack = [(start, [], initial)]
    while stack:
        formula, undo, budget = stack.pop()
        while () not in formula:
            k, core, fixed = matching_core(formula)
            if k > budget:
                raise ArithmeticError("an ordinary reduction increased the deficiency")
            budget = k
            if not k:
                log["matched"] += 1
                word = restore_word(fixed, undo, variables)
                if not all(any(word[abs(lit)] ^ (lit < 0) for lit in row) for row in original):
                    raise ArithmeticError("the ordinary backtrace produced a false clause")
                return word
            if len(core) < len(formula):
                log["outside"] += 1
                undo.append((fixed, 0, ()))
                formula = tuple(formula[i] for i in sorted(core))
                continue
            uses = Counter(lit for row in formula for lit in row)
            pure = next((lit for lit in uses if not uses[-lit]), None)
            if pure is not None:
                log["pure"] += 1
                undo.append(({abs(pure): int(pure > 0)}, 0, ()))
                formula = tuple(row for row in formula if pure not in row)
                continue
            single = next((lit for lit, n in uses.items() if n == 1), None)
            if single is not None:
                log["singular"] += 1
                head = next(row for row in formula if single in row)
                tail = tuple(v for v in head if v != single)
                undo.append((None, single, tail))
                formula = normalize(tail + tuple(v for v in row if v != -single)
                                    if -single in row else row for row in formula if row != head)
                continue
            v = min(map(abs, uses))
            branches = []
            for literal in (-v, v):
                indexed = residual(formula, literal)
                stripped = tuple(row for _, row in indexed)
                new_k, reached, _ = matching_core(stripped)
                if new_k < k:
                    branches.append((normalize(stripped), ({v: int(literal > 0)}, 0, ()), new_k))
                    continue
                if new_k != k:
                    raise ArithmeticError("a polar restriction exceeded its expanding parent")
                original_rows = {indexed[i][0] for i in reached}
                used = {abs(x) for i in original_rows for x in formula[i]}
                tight = set(map(abs, uses)) - used
                projected = [tuple(x for x in row if abs(x) in tight)
                             for i, row in enumerate(formula) if i not in original_rows]
                if not tight or len(projected) != len(tight)+1 or not all(projected):
                    raise ArithmeticError("failed to extract the tight variable set from a stalled branch")
                assignment = satisfy_one_defect(projected)
                log["tight"] += 1
                undo.append((assignment, 0, ()))
                formula = tuple(formula[i] for i in sorted(original_rows))
                budget = k-1
                break
            else:
                log["branches"] += 1
                for child, action, child_budget in branches:
                    stack.append((child, undo + [action], child_budget))
                break
    return None
