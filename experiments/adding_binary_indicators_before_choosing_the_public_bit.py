"""Public proposal on proper CNF. No charts, words, gates or polarities as input.

Derive small consequences by resolution. If a set of six-literal
residuals under one guard has constant odd failure parity, rule that
guard out. Seek one input bit whose two trials separately determine
everything. Return an ordinary fair parity if this search declines.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut, read_cut
from guarding_each_old_clause_against_a_certified_key import Grid, Print, inputs
from recovering_a_witness_from_an_unsigned_public_duration import ok


def row(lits):
    return tuple(sorted(lits, key=abs))


def shorten(triples):
    """Resolve just one differing literal. Ignore subsumed rows."""
    triples = set(map(row, triples))
    binary = set()
    for c in triples:
        for i in range(3):
            if c[:i] + (-c[i],) + c[i+1:] in triples:
                binary.add(c[:i] + c[i+1:])
    left = {c for c in triples if binary.isdisjoint(combinations(c, 2))}
    return binary, left


def punctured(triples):
    occur = defaultdict(list)
    for c in triples:
        for i, x in enumerate(c):
            occur[x].append(c[:i]+c[i+1:])
    return occur


def expansion(binary, triples):
    """Resolve t and three more variables. Extra syntactic tests limit noise.

    From (t or -g or -u) and (-t or -v or -w), resolve the remaining
    -u,-v,-w against the chosen three outer rows. When g holds this
    implies the six-literal disjunction. Demand proper distinct names.
    """
    index = punctured(triples)
    freq = Counter(v for c in binary for v in c)
    groups = defaultdict(set)
    for g, degree in freq.items():
        if degree < 40:
            continue
        for pair in index[-g]:
            for t, minus_u in (pair, pair[::-1]):
                if row((-t, g)) not in binary:
                    continue
                u = -minus_u
                if row((-t, u)) not in binary or row((g, u)) not in binary:
                    continue
                for a, b in index[-t]:
                    if row((g, -a)) not in binary or row((g, -b)) not in binary:
                        continue
                    fixed = set(map(abs, (g,t,u,a,b)))
                    if len(fixed) != 5:
                        continue
                    # An option already using a pivot can never yield
                    # eleven distinct names, regardless of the other legs.
                    legs = [[p for p in index[var] if fixed.isdisjoint(map(abs, p))]
                            for var in (u,-a,-b)]
                    if not all(legs):
                        continue
                    for l, m, r in product(*legs):
                        six = l+m+r
                        if len(set(map(abs, (g,t,u,a,b)+six))) != 11:
                            continue
                        groups[g].add(row(six))
    return groups


def polynomial(c):
    """Squarefree GF(2) coefficients of one violation indicator."""
    forced = [abs(x) for x in c if x < 0]
    optional = [x for x in c if x > 0]
    for k in range(len(optional)+1):
        for sub in combinations(optional, k):
            yield row((*forced, *sub))


def odd(rows):
    terms = set()
    for c in rows:
        terms.symmetric_difference_update(polynomial(c))
    return terms == {()}


def in_span(rows):
    """Is one in the binary span of the supplied violation indicators?"""
    basis = {}
    for c in sorted(rows):
        terms = set(polynomial(c))
        while terms:
            top = max(terms, key=lambda m: (len(m), m))
            if not top:
                return True
            if top not in basis:
                basis[top] = terms
                break
            terms.symmetric_difference_update(basis[top])
    return False


def simplify(rows, units):
    true = set(units)
    while True:
        if any(-v in true for v in true):
            return None, None
        short = {tuple(x for x in c if -x not in true)
                 for c in rows if true.isdisjoint(c)}
        if () in short:
            return None, None
        derived = {c[0] for c in short if len(c) == 1}
        if not derived:
            return true, short
        true.update(derived)
        rows = short


def enrich(rows):
    """Add narrow-pivot ternary versus binary steps and all twin reductions."""
    pairs = {c for c in rows if len(c) == 2}
    triples = rows-pairs
    pos = punctured(triples)
    degrees = Counter(x for c in pairs for x in c)
    extra = set()
    for pair in pairs:
        for x, y in (pair, pair[::-1]):
            if degrees[x] > 8:
                continue
            for rest in pos[-x]:
                if y not in rest and -y not in rest:
                    extra.add(row((y, *rest)))
    plus, t = shorten(triples | extra)
    return pairs | plus | t


def complete(index, trial, count, failed):
    """Touched rows only. True means contradiction or at most one completion."""
    if trial in failed:
        return False
    seen = set()
    stack = [trial]
    while stack:
        x = stack.pop()
        if -x in seen:
            return True
        if x in seen:
            continue
        seen.add(x)
        for rest in index.get(-x, ()):
            if len(rest) == 1 or -rest[1] in seen:
                stack.append(rest[0])
            elif -rest[0] in seen:
                stack.append(rest[1])
    if len(seen) == count:
        return True
    # Starting with any one of these literals can only propagate a subset.
    failed.update(seen)
    return False


def try_one(n, source, info, *, allow_subsets=True):
    binary, triples = shorten(source)
    groups = expansion(binary, triples)
    sums = {-g for g, residuals in groups.items() if odd(residuals)}
    units = set(sums)
    if allow_subsets:
        units.update(-g for g, rows in groups.items() if -g not in sums and in_span(rows))
    info.update(groups=len(groups), odd=len(sums), span=len(units),
                residuals=sum(map(len, groups.values())))
    fixed, rest = simplify(binary | triples, units)
    if fixed is None:
        return
    info.update(fixed=len(fixed), left=len(rest))
    rows = enrich(rest)
    index = punctured(rows)
    failed = set()
    variables = {abs(x) for x in index}
    # Front-loading the two signs of every high-occurrence pivot often
    # certifies that thousands of its consequences cannot finish either.
    for x in variables:
        if len(index[x])+len(index[-x]) > 200:
            complete(index, x, n-len(fixed), failed)
            complete(index, -x, n-len(fixed), failed)
    for v in sorted(variables, key=lambda x: (-len(index[x])-len(index[-x]),x)):
        if v in failed or -v in failed:
            continue
        if all(complete(index, sign, n-len(fixed), failed) for sign in (v, -v)):
            return v


def propose(n, source, rng, info):
    assert all(len(c) == 3 and len(set(map(abs, c))) == 3 and
               all(1 <= abs(x) <= n for x in c) for c in source)
    v = try_one(n, source, info)
    info["position"] = v
    return Cut(1 << (v-1) if v else rng.getrandbits(n), (), 0)


def rename(n, rows, rng):
    columns = list(range(1, n+1))
    rng.shuffle(columns)
    cols = [None] + [(-v if rng.getrandbits(1) else v) for v in columns]
    out = []
    for clause in rows:
        c = [cols[abs(x)] if x > 0 else -cols[-x] for x in clause]
        rng.shuffle(c)
        out.append(tuple(c))
    rng.shuffle(out)
    return cols, out


def relabel(w, cols):
    bits = w.to_bytes((len(cols)+6)//8, "little")
    ans = bytearray(len(bits))
    for j, y in enumerate(cols[1:]):
        bit = (bits[j//8] >> (j%8) & 1) ^ (y < 0)
        ans[(abs(y)-1)//8] |= bit << ((abs(y)-1)%8)
    return int.from_bytes(ans, "little")


def check(n, side, seed):
    rng = Random(seed)
    old = list(inputs(n))
    old = [tuple(rng.sample(c,3)) for c in old]
    rng.shuffle(old)
    p = Print(n, old, Grid.build(side))
    cols, public = rename(p.n, p.rows, rng)
    info = {}
    f = propose(p.n, public, rng, info)
    assert info["odd"] == 2*n and info["position"] is not None
    words = [relabel(p.real(w), cols) for w in (0, (1<<n)-1)]
    assert all(ok(public,w) for w in words)
    assert f(words[0]) != f(words[1])
    for w in words + [0, (1<<p.n)-1] + [rng.getrandbits(p.n) for _ in range(17)]:
        assert f(w) == (w >> (info["position"]-1) & 1)
    assert f == read_cut(f, p.n, 0)
    print(n, side, seed, p.n, len(public), info)


def decoy(seed):
    """An extra six-literal restriction per activation, still uniquely pinned."""
    from guarding_each_old_clause_against_a_certified_key import avoid
    from recovering_a_witness_from_an_unsigned_public_duration import product_gate
    from forced_public_choices_in_two_activation_halves import ternary

    rng = Random(seed)
    n = 5
    p = Print(n, list(inputs(n)), Grid.build(3))
    extras = []
    for q in p.blocks:
        g = q.start+1
        a = [rng.randrange(2) for _ in range(3)]
        b = [rng.randrange(2) for _ in range(3)]
        z = [p.bit() for _ in range(3)]
        t = p.bit()
        assert not any(set(edges) == {0, 4, 8} for edges in p.grid.stars)
        for j, e in enumerate((0,4,8)):
            p.rows.extend(ternary((g,z[j]),p.n))
            p.rows.append((avoid(q.selector[e], a[j]),
                           avoid(q.data[e][a[j]], b[j]), z[j]))
        p.rows.extend(product_gate(t, g, z[0], p.n))
        p.rows.append((-t, -z[1], -z[2]))
        extras.extend(z)
    cols, public = rename(p.n, p.rows, rng)
    direct, plus = {}, {}
    assert try_one(p.n, public, direct, allow_subsets=False) is None and not direct["odd"]
    cut = propose(p.n, public, rng, plus)
    assert plus["span"] == 2*n and plus["position"] is not None
    mask = sum(1 << (v-1) for v in extras)
    words = [relabel(p.real(w) | mask, cols) for w in (0, (1<<n)-1)]
    assert all(ok(public, w) for w in words)
    assert cut(words[0]) != cut(words[1])
    print("extra", p.n, len(public), direct, plus)


if __name__ == "__main__":
    for settings in ((8,3,101), (5,4,102), (3,3,103)):
        check(*settings)
    decoy(177)
