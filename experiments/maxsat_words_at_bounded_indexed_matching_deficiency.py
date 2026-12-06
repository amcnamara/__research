"""Exact indexed-clause MaxSAT when the deficit of the incidence matching is small."""

from collections import Counter, defaultdict, deque

from sat_words_by_maximum_matching_deficiency import deficiency_word, matching_core, residual


def indexed_clauses(rows):
    result = []
    for row in rows:
        literals = set(row)
        if 0 in literals:
            raise ValueError("zero is not a literal")
        if not any(-lit in literals for lit in literals):
            result.append(tuple(sorted(literals, key=abs)))
    return tuple(result)


def truth(lit, word):
    return word.get(abs(lit), 0) ^ (lit < 0)


def rare_clause_word(rows, rare):
    """Orient one occurrence per variable positively and price the remaining all-negative rows."""
    positive = {abs(lit): lit for lit in rare}
    outgoing = {v: set() for v in positive}
    incoming = {v: set() for v in positive}
    demands = []
    for row in rows:
        heads = [abs(lit) for lit in row if lit in rare]
        if not heads:
            demands.append({abs(lit) for lit in row})
            continue
        head, = heads
        for lit in row:
            v = abs(lit)
            if v != head:
                outgoing[head].add(v)
                incoming[v].add(head)

    remaining = {v: len(edges) for v, edges in outgoing.items()}
    sinks = deque(v for v, degree in remaining.items() if not degree)
    while sinks:
        v = sinks.popleft()
        for parent in incoming[v]:
            remaining[parent] -= 1
            if remaining[parent] == 0:
                sinks.append(parent)
    free = {v for v, degree in remaining.items() if degree}
    uncovered = [scope for scope in demands if free.isdisjoint(scope)]
    covers = defaultdict(int)
    for j, scope in enumerate(uncovered):
        seen = set(scope)
        queue = list(scope)
        while queue:
            v = queue.pop()
            covers[v] |= 1 << j
            for child in outgoing[v] - seen:
                seen.add(child)
                queue.append(child)
    representatives = {mask: v for v, mask in covers.items()}
    limit = 1 << len(uncovered)
    paid = [len(uncovered)+1]*limit
    paid[0] = 0
    via = {}
    for mask in range(limit):
        if paid[mask] >= len(uncovered):
            continue
        for extra, v in representatives.items():
            new = mask | extra
            if paid[mask]+1 < paid[new]:
                paid[new] = paid[mask]+1
                via[new] = (mask, v)
    mask = min(range(limit), key=lambda m: paid[m]+len(uncovered)-m.bit_count())
    flipped = set(free)
    queue = []
    while mask:
        mask, v = via[mask]
        if v not in flipped:
            flipped.add(v)
            queue.append(v)
    while queue:
        v = queue.pop()
        for parent in incoming[v]-flipped:
            flipped.add(parent)
            queue.append(parent)
    return {v: int(lit > 0) ^ (v in flipped) for v, lit in positive.items()}


def restore_cost_word(model, history):
    word = model.copy()
    for action, data in reversed(history):
        if action == "fixed":
            word.update(data)
        elif action == "resolve":
            for literal, tail in data:
                word[abs(literal)] = int(literal > 0) ^ any(truth(lit, word) for lit in tail)
        else:
            projected, outside = data
            skip = next((i for i, tail in enumerate(outside) if any(truth(lit, word) for lit in tail)), 0)
            deficit, _, matched = matching_core(projected[:skip]+projected[skip+1:])
            if deficit:
                raise ArithmeticError("tight backtrace is missing a matching")
            word.update(matched)
    return word


def optimum_word(clauses, *, limit=None, counts=None):
    original = tuple(map(tuple, clauses))
    variables = {abs(lit) for row in original for lit in row}
    first = indexed_clauses(original)
    initial, _, _ = matching_core(first)
    if limit is not None and initial > limit:
        raise ValueError("the indexed maximum clause deficiency exceeds the supplied limit")
    log = Counter() if counts is None else counts

    def solve(formula):
        history = []
        while True:
            # Empty rows cost a constant on this branch. Final comparison uses the original rows.
            formula = tuple(row for row in formula if row)
            deficit, core, fixed = matching_core(formula)
            if not deficit:
                word = fixed
                log["matched"] += 1
                break
            if len(core) < len(formula):
                history.append(("fixed", fixed))
                formula = tuple(formula[i] for i in sorted(core))
                log["outside"] += 1
                continue
            if deficit == 1:
                word = deficiency_word(formula, limit=1)
                if word is None:
                    # All clauses except any one in this minimal maximum-deficit core are matchable.
                    rest, _, word = matching_core(formula[1:])
                    if rest:
                        raise ArithmeticError("one-defect backtrace did not saturate the remaining clauses")
                log["one"] += 1
                break
            positions = defaultdict(list)
            for i, row in enumerate(formula):
                for lit in row:
                    positions[lit].append(i)
            pure = {lit for lit in positions if -lit not in positions}
            if pure:
                history.append(("fixed", {abs(lit): int(lit > 0) for lit in pure}))
                formula = tuple(row for row in formula if pure.isdisjoint(row))
                log["pure"] += len(pure)
                continue
            used = set()
            joined = []
            resolutions = []
            for v, indices in positions.items():
                if v < 0 or len(indices) != 1 or len(positions[-v]) != 1:
                    continue
                i, j = indices[0], positions[-v][0]
                if i in used or j in used:
                    continue
                tail = tuple(x for x in formula[i] if x != v)
                joined.append(tail+tuple(x for x in formula[j] if x != -v))
                resolutions.append((v, tail))
                used.update((i, j))
            if used:
                history.append(("resolve", resolutions))
                formula = tuple(row for i, row in enumerate(formula) if i not in used)+indexed_clauses(joined)
                log["resolution"] += len(resolutions)
                continue
            v = next((lit for lit in positions if lit > 0 and len(positions[lit]) >= 2
                      and len(positions[-lit]) >= 2), None)
            if v is not None:
                choices = (v, -v)
            else:
                rare = {lit for lit, hits in positions.items() if len(hits) == 1}
                pair = next((tuple(lit for lit in row if lit in rare) for row in formula
                             if sum(lit in rare for lit in row) >= 2), ())
                if not pair:
                    log["rare_terminal"] += 1
                    word = rare_clause_word(formula, rare)
                    break
                choices = (-pair[0], -pair[1])
            branches = []
            for literal in choices:
                indexed = residual(formula, literal)
                stripped = tuple(row for _, row in indexed)
                child, reached, _ = matching_core(stripped)
                if child < deficit:
                    branches.append((literal, stripped))
                    continue
                if child != deficit:
                    raise ArithmeticError("a polar restriction increased maximum deficiency")
                retained = {indexed[i][0] for i in reached}
                visible = {abs(lit) for i in retained for lit in formula[i]}
                interior = {abs(lit) for lit in positions}-visible
                touched = [row for i, row in enumerate(formula) if i not in retained]
                projected = [tuple(lit for lit in row if abs(lit) in interior) for row in touched]
                if not interior or len(touched) != len(interior)+1 or not all(projected):
                    raise ArithmeticError("stalled branch has no tight variable set")
                assignment = deficiency_word(projected, limit=1)
                formula = tuple(formula[i] for i in sorted(retained))
                if assignment is not None:
                    history.append(("fixed", assignment))
                    log["tight_sat"] += 1
                else:
                    outside = [tuple(lit for lit in row if abs(lit) not in interior) for row in touched]
                    formula += indexed_clauses([tuple(lit for row in outside for lit in row)])
                    history.append(("tight", (projected, outside)))
                    log["tight_price"] += 1
                break
            else:
                log["branches"] += 1
                best = len(formula)+1
                for lit, stripped in branches:
                    candidate = solve(stripped)
                    candidate[abs(lit)] = int(lit > 0)
                    cost = sum(not any(truth(x, candidate) for x in row) for row in formula)
                    if cost < best:
                        word, best = candidate, cost
                break
        return restore_cost_word(word, history)

    selected = solve(first)
    word = {v: selected.get(v, 0) for v in variables}
    cost = sum(not any(truth(lit, word) for lit in row) for row in original)
    return word, cost
