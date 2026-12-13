"""Price arbitrary parity reads on actual cut incidences and test both signs."""
from collections import Counter
from itertools import combinations, product
from math import isqrt

from check_high_order_marker_marginals_on_linear_prism_colors import (
    connect, enumerate_piece, piece,
)
from hidden_walsh_query_on_the_colored_matched_prism import (
    CandidateSpace, decide, direct_signs, hidden_piece, live_draw, live_walsh, parity,
    sample_sign,
)


def all_masks(m):
    return [i for i in range(1 << m) if i.bit_count() >= (m+1)//2 and i.bit_count() >= 2]


def connected(data):
    parent = {}
    def root(a):
        path = []
        while a in parent:
            path.append(a)
            a = parent[a]
        for x in path:
            parent[x] = a
        return a
    rows = {}
    for i, triple in enumerate(data):
        for col in enumerate(triple):
            a, b = root(i), root(rows.setdefault(col, i))
            if a != b:
                parent[a] = b
    return len(parent) == len(data)-1


def walsh(values):
    values = list(values)
    step = 1
    while step < len(values):
        for i in range(len(values)):
            if i & step:
                a, b = values[i-step], values[i]
                values[i-step], values[i] = a+b, a-b
        step *= 2
    return values


def inspect_cut(m, right_records, cut):
    """Use individual labelled incidences. There are three per port."""
    weights = Counter()
    for port, word in right_records:
        used = 0
        for j, triple in enumerate(cut):
            for i, name in enumerate(triple):
                if word >> (name-1) & 1:
                    used |= 1 << (3*j+i)
        weights[used, port & 1] += 1
    return weights


def check_reads(m, a, d, weights):
    live, off = [], []
    n = 1 << (3*(m+1))
    for y in range(n):
        live.append(weights[y, 1])
        off.append(weights[y, 0])
    # Every query on arbitrary individual incidences including the inactive tag.
    # Compare all three answers with the effective frequency recovered from the query.
    repeated = 0
    for mask, (x, y) in enumerate(zip(walsh(live), walsh(off), strict=True)):
        series = [mask >> (3*j) & 7 for j in range(m+1)]
        freq = sum(((v ^ (v >> 1)) & 1) << j for j, v in enumerate(series))
        z = (-1)**sum(bool(v & 2) for v in series)
        answer = live_walsh(m, a, d, freq >> 1)
        assert y == z and x == z * (-1)**(freq & 1) * answer
        assert x+y == z * (1 + (-1)**(freq & 1) * answer)
        repeated += bool(x and freq >> 1)
    assert repeated == 1 << (2*m+3)
    return 3*n


def comparison(m, supports):
    left, holes = piece(m, None)
    choices = enumerate_piece(left, holes)
    assert Counter(key for key, _ in choices) == {0: 1, 1: 2}
    n = 9*left.m
    common = None
    total, pairs, services, read, tested = (0,)*5
    marginals = {}
    for a, d in product(supports, range(2)):
        right, holes2 = hidden_piece(m, a, d)
        assert holes == holes2
        records = enumerate_piece(right, holes)
        data, split = connect(left, right, holes)
        assert len(data) == 162*(7*m+2) and connected(data)
        count = 1 + (1 << (m-1))
        assert len(records) == count
        ports = Counter(port for port, _ in records)
        assert ports == Counter([0]+[1+2*x for x in range(1 << m) if parity(a, x)==d])
        assert direct_signs(m, edges=data) == direct_signs(
            m, successor=split.program.successor) == (a, d)
        cut = tuple(right.parts()[2][j] for j in holes)
        contact_colors = set(holes) | {n//3+i for i in holes}
        front = [(i, edge) for i, edge in enumerate(data) if i < n or edge[2] in contact_colors]
        snapshot = (front, cut, len(data), count, right.default, split.program.default)
        if common is None:
            common = snapshot
        assert common == snapshot
        weights = inspect_cut(m, records, cut)
        for r in range((m+1)//2):
            for positions in combinations(range(m), r):
                mask = 7 + sum(7 << (3*(j+1)) for j in positions)
                cnt = Counter()
                for (selected, guard), v in weights.items():
                    cnt[guard, selected & mask] += v
                assert cnt == marginals.setdefault(mask, cnt)
                tested += 1
        read += check_reads(m, a, d, weights)
        sum_answer = Counter()
        for (u, s), (v, t) in product(choices, records):
            pairs += 1
            word = s | (t << n)
            valid = all(sum(word >> (j-1) & 1 for j in row) == 1 for row in split.rows)
            assert valid == (u == v)
            if valid:
                value = split.lift(word)
                assert split.decode(value) == word
                assert value >> 3 & 1 == u
                sum_answer[u] += 1
                services += 1
        assert (sum_answer[0], sum_answer[1]) == (1, 2-2*d)
        total += count
    print('Named cut: m, supports, labels, right words, all joins, lifted, marginals, reads',
          m, len(supports), len(data), total, pairs, services, tested, read, flush=True)


def written_only(m):
    """No table solver for the largest displayed control."""
    left, holes = piece(m, None)
    for a, d in ((1 << m)-1, 0), (sum(1 << j for j in range(0, m, 2)), 1):
        right, _ = hidden_piece(m, a, d)
        data, split = connect(left, right, holes)
        assert direct_signs(m, edges=data) == (a, d)
        assert direct_signs(m, successor=split.program.successor) == (a, d)
    print('Numbered m, edges, inspected per graph, per service',
          m, len(data), 2*(5*m-1), 4*(5*m-1), flush=True)

def mixed_price(m):
    """Measure exact mixture moments, post-sample search and literal Grover steps."""
    A = all_masks(m)
    D = len(A)
    q = 1 << m
    for a, d in product(A, range(2)):
        assert Counter(live_draw(m, a, d, x) for x in range(q)) == Counter(
            {v: 2 for v in range(q) if parity(v, a) == d})
    for s in range(m):
        mass, sqerr, total = [0, 0], [0, 0], q**s
        read = 0
        checked = virtual = successful = worst = 0
        for X in product(range(q), repeat=s):
            Xspace = CandidateSpace(m, X)
            guesses = [Xspace.name(i) for i in range(Xspace.size)]
            assert len(set(guesses)) == Xspace.size
            assert set(guesses) == {j for j in range(q) if all(parity(x,j) for x in X)}
            for d in range(2):
                matches = [j for j in A if all(parity(x,j) == d for x in X)]
                weight = len(matches)*(1 << s)
                mass[d] += weight
                sqerr[d] += (weight-D)**2
                assert weight <= D*(1 << s)
                checked += 1
                for a in matches:
                    used = []
                    def ask(y):
                        used.append(y)
                        return live_walsh(m, a, d, y)
                    out = decide(m, X, ask)
                    assert d == 1 or out == 0
                    assert out == int(d and len(Xspace.equations) == s)
                    assert len(used) <= 1 << (m-s)
                    worst = max(worst, len(used))
                    read += len(used)
                    if len(Xspace.equations) == s:
                        successful += 1
                        virtual += grover(guesses, ask, d)
        assert mass == [total*D]*2
        assert sqerr == [total*D*((1 << s)-1)]*2
        print('Samples, likelihoods, full-rank runs, classical reads, cap, virtual reads',
              s, checked, successful, read, worst, virtual)


def grover(guesses, ask, d):
    """Count, sign kick, uncompute. Common denominator tracked by integers."""
    width = len(guesses)
    reps = isqrt(width)//2
    num, den = [1]*width, 1
    for _ in range(reps):
        for i, freq in enumerate(guesses):
            word = ask(freq)
            if word < 0:
                num[i] = -num[i]
            assert word ^ ask(freq) == 0
        twice = 2*sum(num)
        num = [twice-width*x for x in num]
        den *= width
        assert sum(x*x for x in num) == width*den*den
    win = sum(x*x for x, freq in zip(num, guesses) if ask(freq) < 0)
    assert (5*win >= 2*width*den*den) if d else win == 0
    return 2*reps+1


def sample_only():
    m = 3
    for a, d in product(all_masks(m), range(2)):
        good = [i for i in range(1 << m) if parity(i, a) == d]
        draws, wrong = 0, 0
        for X in product(good, repeat=m+2):
            draws += 1
            wrong += int(sample_sign(m, X) != d)
        assert (4*wrong <= draws) if not d else wrong == 0
    print('Direct live samples, total tests', 2*len(all_masks(m))*draws)


def large():
    m = 120
    a = sum(1 << i for i in range(m) if i%5)
    for d in range(2):
        X = [live_draw(m, a, d, 1 << i) for i in range(m) if i != 1]
        assert len(CandidateSpace(m, X).equations) == m-1
        assert sample_sign(m, X + [live_draw(m,a,d,0)]) == d
        draws = X[:m-10]
        calls = []
        def ask(y):
            calls.append(y)
            return live_walsh(m, a, d, y)
        assert decide(m, draws, ask) == d
        visits = len(calls)
        space = CandidateSpace(m, draws)
        trace = grover([space.name(i) for i in range(space.size)], ask, d)
        print('Growing parity: m, sign, samples, width, classical, coherent',
              m, d, len(draws), space.size, visits, trace)


if __name__ == "__main__":
    mixed_price(4)
    sample_only()
    large()
    comparison(3, all_masks(3))
    comparison(4, [5,11,15])
    written_only(10)
