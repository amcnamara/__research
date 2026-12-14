"""Certificates for the raw local LP, without enumerating its polynomially many tables."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from check_binary_pin_degree_on_a_fixed_prime_thirteen_host import graph
from check_signed_joint_pins_on_five_parallel_planes import formula_with_offsets
from combining_dense_window_errors_at_a_pigeonhole_pin import chain, source
from compressed_public_address_on_a_verified_sat_assignment import Field, Selector
from fixed_prime_rows_for_an_arbitrary_public_sat_input import anchor, host, solve
from real_capacity_from_signed_selector_scopes import complete, test


def reference():
    rows = list(anchor())
    assert len(rows) == 63
    data = "".join(" ".join(map(str, (*r, *r.values())))+"\n" for r in rows)
    path = Path(__file__).with_name("filter_the_prime_reference_by_four_positive_letters.cpp")
    with TemporaryDirectory() as d:
        exe = Path(d)/"prune"
        run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
             str(path), "-o", str(exe)], check=True)
        lines = run([exe], text=True, check=True, capture_output=True, input=data).stdout
    assert lines.splitlines() == [
        "three-site controls 35 retained 78125",
        "240 19127 28707", "204 16543 1489", "170 1211 13", "150 13 1",
        "zero pairs 1 28", "zero pairs 2 28"]
    print(lines, end="")


P = 13
ALL = (1 << P)-1


def masks(n, seed):
    """Each raw bit as a function of a single relative letter or a constant."""
    rng = Random(seed)
    end = n*(2*P-3)+4
    names = rng.sample(range(1, end), end-1)
    out = {}

    def save(x, group, hits):
        assert abs(x) not in out
        out[abs(x)] = group, hits if x > 0 else ALL ^ hits

    def take():
        return names.pop()*rng.choice((-1, 1))

    for _ in range(3):
        save(take(), -1, 0)
    origin = [rng.randrange(P) for _ in range(n)]
    cells = [tuple(take() for _ in range(P)) for _ in range(n)]
    for i, group in enumerate(cells):
        order = rng.sample(group, P)
        remain = ALL
        for j, x in enumerate(order):
            one = 1 << ((group.index(x)-origin[i]) % P)
            save(x, i, one)
            remain ^= one
            if 1 <= j < P-2:
                save(take(), i, remain)
    assert not names and len(out) == end-1
    return out


def check_four(coeff, h, rows, names):
    """One window per 4-set. Check consistency and every zero constraint."""
    index = {}
    pairs = set()
    for row, offset in zip(coeff, h):
        scope = frozenset(row)
        assert len(scope) == 3 and scope not in index
        for pair in combinations(sorted(scope), 2):
            assert pair not in pairs
            pairs.add(pair)
        index[scope] = row, offset
        # Uniform on allowed triples gives exactly uniform marginals on all pairs.
        for a in row.values():
            assert all(sum((a*x+v-offset+2) % P < 5 for x in range(P)) == 5
                       for v in range(P))
    hits = Counter()
    for clause in rows:
        bad = {}
        for x in clause:
            site, mask = names[abs(x)]
            bad[site] = bad.get(site, ALL) & (ALL ^ mask if x > 0 else mask)
        if not all(bad.values()):
            continue
        assert -1 not in bad and len(bad) == 3
        assert all(mask.bit_count() == 1 for mask in bad.values())
        key = frozenset(bad)
        row, center = index[key]
        val = sum(a*(bad[site].bit_length()-1) for site, a in row.items())
        assert (val-center+2) % P >= 5
        hits[key] += 1
    assert set(hits) == set(index) and set(hits.values()) == {8*P**2}
    assert sum(hits.values()) == 193336


def signed():
    seed = 419
    terms = [tuple(s*i for i, s in enumerate(signs, 1))
             for signs in product((-1, 1), repeat=3)]
    names = masks(47, seed)
    fixed = {i: m & 1 for i, (site, m) in names.items()}
    for bad in (False, True):
        source_rows = terms if bad else terms[:-1]
        coeff, h = host(3, source_rows)
        raw, planted, _ = formula_with_offsets(coeff, P, seed, h)
        assert fixed == planted and len(raw) == 197526 and len(names) == 1084
        check_four(coeff, h, raw, names)
        fail = sum(not any(fixed[abs(x)] == int(x > 0) for x in c) for c in raw)
        assert fail == int(bad)
        proposal = solve(raw)
        print("four-site law covers", len(raw), "clauses, zero-word failures", fail)
        if bad:
            assert proposal is None
            continue
        assert fixed == proposal
        for bit in (0, 1):
            result = Selector(fixed, raw, bit)
            field = Field(result.Q)
            point = [0, 1]*19+[2]
            direction = [0, 1]+[0]*37
            hit = result.dense(field, point, direction, 7)
            assert hit
            x = hit & -hit
            x = min(x, field.rotation(x), field.rotation(field.rotation(x)))
            w, tie, stitch = result.address_rows(field, point, direction, 7, x)
            assert sum(w) == 2 and tie == stitch and any(tie)
            print("selector sample", bit, result.Q, hit, w, tie, stitch)


def switched():
    # Local conditional law on one pigeon. With the switch off only zero survives.
    choices = []
    for s,a,b,c,y in product(range(2), repeat=5):
        if (not s or a or y) and (not y or b or c) and (not y or s) and (
                not y or not a) and a+b+c <= 1 and max(a,b,c) <= s:
            choices.append((s,a,b,c,y))
    assert len(choices) == 4 and all(a+b+c == s and y == s-a for s,a,b,c,y in choices)
    for m in (13, 26, 50):
        incidence = chain(m, 106)
        n, rows, edges = source(incidence)
        counts = Counter(h for holes in incidence for h in holes)
        assert len(edges) == m and len(counts) == m-1 and max(counts.values()) <= 5
        assert test(rows, {1: 1}) == "Hall"
        status, word, calls = complete(rows)
        assert status == "verified" and len(word) == n and not any(word.values())
        print(m, "pigeons", len(rows), "clauses, quotient comparison", calls)
    tiny = graph()[0]
    assert test(tiny, {1: 1}) == "Hall" and complete(tiny)[0] == "verified"


def top():
    # A parity change to just the top table of nine nonrepresentative copy bits.
    words = tuple(product((0, 1), repeat=9))
    even = [x for x in words if not sum(x) % 2]
    assert len(even) == 256 and len(words) == 512
    for i in range(9):
        assert len({x[:i]+x[i+1:] for x in even}) == 256
    print("nine strict projections unchanged")


if __name__ == "__main__":
    reference()
    switched()
    top()
    signed()
