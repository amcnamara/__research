"""Enumerate signed quotient prefixes and compare the perfect-completion law to graph reachability."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb

from gap_robust_nae_neighborhoods import printed_source, rail_source


def encode(rows):
    return [tuple(2 * site + sign for site, sign in row) for row in rows]


def simplify(row):
    row = tuple(dict.fromkeys(row))
    return None if any(lit ^ 1 in row for lit in row) else row


def normal(rows):
    kept = (simplify(row) for row in rows)
    return tuple(sorted({tuple(sorted(row)) for row in kept if row is not None}))


def substitution(left, right):
    high, low = sorted((left // 2, right // 2), reverse=True)
    assert high != low
    return high, 2 * low + (1 ^ (left & 1) ^ (right & 1))


def substitute(lit, source, target):
    return target ^ (lit & 1) if lit // 2 == source else lit


@lru_cache(maxsize=60000)
def satisfiable(rows):
    """Solve just the supplied NAE rows, with no access to unseen link clauses."""
    if not rows:
        return True
    shortest = min(rows, key=len)
    if len(shortest) < 2:
        return False
    if len(shortest) == 2:
        source, target = substitution(*shortest)
        return satisfiable(normal(tuple(substitute(lit, source, target) for lit in row) for row in rows))
    members = set(rows)
    for row in rows:
        for lit in row:
            base = tuple(other for other in row if other != lit)
            mate = tuple(sorted((*base, lit ^ 1)))
            if mate in members:
                return satisfiable(normal((members - {row, mate}) | {base}))
    degree = Counter(lit // 2 for row in rows for lit in row)
    for row in rows:
        if any(degree[lit // 2] == 1 for lit in row):
            return satisfiable(tuple(other for other in rows if other != row))
    return any(satisfiable(normal((*rows, pair))) for pair in combinations(shortest, 2))


def literal_ball(residual, start, radius):
    incident = defaultdict(list)
    for j, row in residual.items():
        for lit in row:
            incident[lit // 2].append(j)
    seen = {start}
    wave = {start}
    for _ in range(radius // 2):
        wave = {other for j in wave for lit in residual[j] for other in incident[lit // 2]} - seen
        if not wave:
            break
        seen.update(wave)
    return seen


def restrict(state, live):
    """Keep exactly the parity relations still observable on unprocessed rows."""
    projected = [2 * site for site in range(len(state))]
    roots = {}
    for site in live:
        representative, sign = divmod(state[site], 2)
        first, first_sign = roots.setdefault(representative, (site, sign))
        projected[site] = 2 * first + (first_sign ^ sign)
    return tuple(projected)


def literal_columns(sites):
    """Packed truth tables over full words for an independent finite feasibility check."""
    count = 1 << sites
    all_words = (1 << count) - 1
    columns = []
    for site in range(sites):
        span = 1 << site
        column = ((1 << span) - 1) << span
        step = 2 * span
        while step < count:
            column |= column << step
            step *= 2
        columns.extend((column, column ^ all_words))
    return all_words, columns


def word_control(rows, columns, all_words):
    possible = all_words
    for row in rows:
        distinct = 0
        for a, b in combinations(row, 2):
            distinct |= columns[a] ^ columns[b]
        possible &= distinct
    return bool(possible)


def run_rule(rows, radius, groups=0, exhaustive=False):
    """Carry the exact probability of every reachable signed quotient."""
    sites = 1 + max(lit // 2 for row in rows for lit in row)
    live = [()] * (len(rows) + 1)
    for i in reversed(range(len(rows))):
        live[i] = tuple(sorted(set(live[i + 1]) | {lit // 2 for lit in rows[i]}))
    states = {tuple(2 * site for site in range(sites)): Fraction(1)}
    profile = defaultdict(Fraction)
    candidate_count = word_checks = skipped = 0
    if exhaustive:
        all_words, columns = literal_columns(sites)
    for i in range(len(rows)):
        later = defaultdict(Fraction)
        for state, mass in states.items():
            if groups and i == 3 * groups:
                count = 0
                for group in range(groups):
                    b, c = rows[3 * group][1:]
                    u = state[b // 2] ^ (b & 1)
                    v = state[c // 2] ^ (c & 1)
                    if u // 2 == v // 2:
                        assert u ^ v == 1
                        count += 1
                profile[count] += mass
            residual = {}
            for j in range(i, len(rows)):
                row = simplify(state[lit // 2] ^ (lit & 1) for lit in rows[j])
                if row is not None:
                    residual[j] = row
            if i not in residual:
                later[restrict(state, live[i + 1])] += mass
                skipped += 1
                continue
            ball = literal_ball(residual, i, radius)
            future = [residual[j] for j in sorted(ball - {i})]
            choices = []
            for pair in combinations(residual[i], 2):
                candidate_count += 1
                condition = (*future, pair)
                possible = satisfiable(normal(condition))
                if exhaustive:
                    assert possible == word_control(condition, columns, all_words)
                    word_checks += 1
                if possible:
                    source, target = substitution(*pair)
                    merged = tuple(substitute(lit, source, target) for lit in state)
                    choices.append(restrict(merged, live[i + 1]))
            for new in choices:
                later[new] += mass / len(choices)
        states = later
    return sum(states.values()), dict(profile), candidate_count, word_checks, skipped


def counted_risks(rows, groups, radius):
    """Compute M(r) directly on the successful branch using only visible port edges."""
    prefix = 3 * groups
    risks = 0
    for i in range(prefix):
        seen = literal_ball(dict(enumerate(rows[i:], i)), i, radius)
        graph = defaultdict(list)
        for j in range(prefix, len(rows), 2):
            assert (j in seen) == (j + 1 in seen)
            if j in seen:
                u, v, _ = (lit // 2 for lit in rows[j])
                graph[u].append(v)
                graph[v].append(u)
        _, start, end = (lit // 2 for lit in rows[i])
        reached = {start}
        queue = deque([start])
        while queue:
            for other in graph[queue.popleft()]:
                if other not in reached:
                    reached.add(other)
                    queue.append(other)
        risks += end not in reached
    return risks


def euler_split_fixture():
    """Split each vertex of K5 at its two visits on an Euler tour, yielding a ten-port cycle."""
    graph = [set(range(5)) - {i} for i in range(5)]
    stack, tour = [0], []
    while stack:
        u = stack[-1]
        if graph[u]:
            v = min(graph[u])
            graph[u].remove(v)
            graph[v].remove(u)
            stack.append(v)
        else:
            tour.append(stack.pop())
    visits = Counter()
    path = []
    for group in reversed(tour[1:]):
        path.append(2 * group + visits[group])
        visits[group] += 1
    assert len(set(path)) == 10 and set(visits.values()) == {2}
    edges = list(zip(path, path[1:] + path[:1]))
    assert {tuple(sorted((u // 2, v // 2))) for u, v in edges} == set(combinations(range(5), 2))
    return edges


def main():
    candidates = literal_tests = tautologies = 0
    rail_cases = 0
    for length in (1, 2, 5):
        for switch in (0, 29):
            rows = encode(rail_source(length, switch)[0])
            for radius in (0, 1, 2, 3, 6):
                prob, _, ct, brute, skipped = run_rule(rows, radius, exhaustive=length == 1)
                assert prob == (Fraction(2, 3)**length if radius < 2 else 1)
                candidates += ct
                literal_tests += brute
                tautologies += skipped
                rail_cases += 1
    fixtures = [(2, [(0, 2), (2, 1), (1, 3)], 1),
                (5, euler_split_fixture(), 3)]
    summaries = []
    for groups, links, girth in fixtures:
        series = []
        for switch in (0, 37):
            rows = encode(printed_source(groups, links, switch)[0])
            for radius in range(9):
                prob, forced, ct, brute, skipped = run_rule(rows, radius, groups, exhaustive=groups == 2)
                risks = counted_risks(rows, groups, radius)
                assert prob == Fraction(2, 3) ** risks
                if 2 * (radius // 2) < girth:
                    expected = {h: comb(groups, h) * Fraction(19, 27)**h * Fraction(8, 27)**(groups-h)
                                for h in range(groups + 1)}
                    assert forced == expected
                if radius >= 6:
                    assert prob == 1
                if not switch:
                    series.append(risks)
                else:
                    assert risks == series[radius]
                candidates += ct
                literal_tests += brute
                tautologies += skipped
        summaries.append(series)
    assert Fraction((648 // 2 - 2)**2, 2 * 648 * 64) > 1
    print(f"Verified {rail_cases} signed rail cases and 36 connected port cases.")
    print(f"Checked {candidates:,} quotient choices and {tautologies:,} skipped tautologies across reachable states.")
    print(f"Full-word tables independently matched {literal_tests:,} candidate tests.")
    print(f"M(r) at radii zero through eight on the two port fixtures: {summaries}")


if __name__ == "__main__":
    main()
