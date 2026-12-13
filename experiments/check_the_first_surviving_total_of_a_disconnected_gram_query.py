"""Actual tiny Gram log, exhaustive flow supports, exact log-prefix exercise."""
from itertools import product
from random import Random
from shared_integer_from_numbered_cubic_tables import totals
from orient_disconnected_fields_by_the_first_surviving_gram_total import search


def real_trace():
    from shared_integer_from_numbered_cubic_tables import settle
    ids = tuple(range(15))
    signs = (1,)+(-1,)*14
    right = {q: (signs, 0) for q in (3,5)}
    tables = {(i,): {(int(i == 0),)} for i in ids}
    log = {}
    assert settle(tables, len(ids), ids, right, log)
    assert log["values"] == [0, 15]
    assert log[0]["failure"] == "linear" and log[15]["steps"] == 1
    print("Actual rounded Gram prefix", log["values"], log[0], log[15], flush=True)


def attainable(bits):
    """Mask bit w witnesses count w. Each edge is a group of 30 tokens."""
    # One-sided relaxation: let individual token destinations ignore capacity.
    loose = (1 << 14)-1  # the thirteen spare sites
    # Real assignments: across each cut send f positive and 15-f negative.
    exact = loose
    for a, b in zip(bits, bits[1:]+bits[:1]):
        for sign in (0, 1):
            for _ in range(15):
                loose = (loose << (sign == a)) | (loose << (sign == b))
        expanded = 0
        for f in range(16):
            made = (15-f if a else f)+(f if b else 15-f)
            expanded |= exact << made
        exact = expanded
    assert exact == loose
    values = {w for w in range(exact.bit_length()) if exact >> w & 1}
    ell = sum(a != b for a, b in zip(bits, bits[1:]+bits[:1]))
    k = 15*len(bits)
    assert values == set(range(k-15*ell, k+14+15*ell))
    eligible = sorted(w for w in values if w % 15 == 14)
    assert len(eligible) == 2*ell
    if eligible:
        assert eligible[0] == k-15*ell+14
    return values


def run(m):
    rng = Random(184901+m)
    # Mix group positions, reverse individual representatives and permute
    # the rows independently. Each system is independent of the hidden links.
    labels = [j for j in range(m) for _ in range(30+13*(j == 0))]
    rng.shuffle(labels)
    ids = tuple(rng.sample(range(10**6), len(labels)))
    base = [rng.choice((-1, 1)) for _ in ids]
    eq = {}
    for q in (3, 5):
        rows = []
        for j in range(m):
            row = {(i,): v for i, a, v in zip(ids, labels, base) if a == j}
            row[()] = int(j == 0)+sum(v == -1 for v in row.values())
            rows.append(row)
        rng.shuffle(rows)
        eq[q] = rows
    allowed = {bits: attainable(bits) for bits in product((0, 1), repeat=m)}
    longest = late = 0
    for rest in product((0, 1), repeat=m-1):
        link = (0,)+rest
        # Generate exactly the attempted-total keys of the real loop from
        # the proven large-instance characterization. No Gram solve here.
        def replay(rows, log):
            assert rows[3][0] == rows[5][0]
            by_group = {}
            for a, v, got in zip(labels, base, rows[3][0]):
                which = link[a] ^ int(got != v)
                assert by_group.setdefault(a, which) == which
            bits = tuple(by_group[j] for j in range(m))
            vals = totals(len(ids), rows)
            assert vals == list(range(14, 30*m+14, 15))
            log['values'] = vals
            for w in vals:
                log[w] = {}
                if w in allowed[bits]:
                    return True
                log[w]['failure'] = 'excluded by the rounded bound'
            return False

        info = {}
        assert not search(eq, ids, replay, info)
        expected = tuple(v*(-1 if link[a] else 1) for a, v in zip(labels, base))
        assert info['excluded'] in (expected, tuple(-v for v in expected))
        longest = max(longest, info['trials'])
        if 'edges' in info:
            assert info['edges'] == m
            late += 1
    assert longest <= 2+m+m*(m-1)//2
    if m >= 6:
        assert late
    print('Pool count, normalized link patterns, cases needing reconstruction, calls',
          m, 2**(m-1), late, longest, flush=True)


if __name__ == '__main__':
    real_trace()
    for n in 3, 5, 6, 7, 8:
        run(n)
