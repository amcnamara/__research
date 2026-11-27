"""Exact fiber division at a supplied three-hole packing and cut pseudo-moments."""

from collections import defaultdict, deque
from itertools import combinations, product
from random import Random
import shutil
import subprocess

from one_defect_exact_covers import compile_instance


def fibers():
    solver = shutil.which("z3")
    assert solver, "Physical fiber enumeration uses z3."
    queries = rows_tested = 0
    for truth in range(16):
        original = []
        for x in range(4):
            if not (truth >> x & 1):
                original.append([-(i + 1) if x >> i & 1 else i + 1 for i in range(2)])
        source = original + [[1, -1], [2, -2]]
        rows, signed, removed = compile_instance(2, source)
        rows_tested += len(rows)
        packing = {i for i, value in enumerate(signed) if value == 1} - removed
        vstar = signed.index(-1)
        # Three zeros-gadget rows, then complement rows for bits one, two and gate.
        starts = [6 + 4*(len(original) + i) for i in range(2)]
        guards = [rows[3*(k + 1)][2] for k in starts]
        outputs = [rows[3*k][1] for k in starts]
        assert not (set(guards + outputs + [vstar]) & packing)
        terms = ["(set-logic QF_FD)"]
        terms += [f"(declare-const b{i} Bool)" for i in range(len(rows))]
        terms += [f"(assert (not b{i}))" for i in guards + [vstar]]
        holes = []
        for row in rows:
            bits = " ".join(f"b{i}" for i in row)
            terms.append(f"(assert ((_ at-most 1) {bits}))")
            if set(row) & packing:
                terms.append(f"(assert (or {bits}))")
            else:
                holes.append(bits)
        assert len(holes) == 3
        correct = []
        for mask in range(8):
            terms.append("(push)")
            for j, bits in enumerate(holes):
                want = f"(or {bits})"
                if not (mask >> j & 1):
                    want = f"(not {want})"
                terms.append(f"(assert {want})")
            for x in range(4):
                lits = [f"b{q}" if x >> i & 1 else f"(not b{q})"
                        for i, q in enumerate(outputs)]
                terms.append(f"(check-sat-assuming ({' '.join(lits)}))")
                yes = (mask == 0 and x == 0) or (mask == 7 and bool(truth >> x & 1))
                correct.append("sat" if yes else "unsat")
            terms.append("(pop)")
        ans = subprocess.run([solver, "-in"], input="\n".join(terms), check=True,
                             capture_output=True, text=True)
        assert ans.stdout.split() == correct
        queries += len(correct)
    return queries, rows_tested


def pseudo_check(rng):
    # Spanning-tree gauge computes residual cut cosets and the two possible shores.
    n = 70
    while True:
        edges = []
        for _ in range(3):
            ids = list(range(n))
            rng.shuffle(ids)
            edges.extend(tuple(sorted(pair)) for pair in zip(ids[::2], ids[1::2]))
        if len(set(edges)) != len(edges):
            continue
        adj = defaultdict(list)
        for j, (a, b) in enumerate(edges):
            adj[a].append((j, b))
            adj[b].append((j, a))
        paths = {0: 0}
        queue = deque([0])
        while queue:
            a = queue.popleft()
            for j, b in adj[a]:
                if b not in paths:
                    paths[b] = paths[a] ^ (1 << j)
                    queue.append(b)
        if len(paths) == n:
            break
    m = len(edges)

    def gauge(mask):
        shore = sum(((paths[i] & mask).bit_count() % 2) << i for i in range(n))
        boundary = sum((((shore >> a) ^ (shore >> b)) & 1) << j
                       for j, (a, b) in enumerate(edges))
        return mask ^ boundary, shore

    def sign(shore):
        if shore.bit_count() > n // 2:
            shore ^= (1 << n) - 1
        assert shore.bit_count() < n // 2
        return -1 if shore & 1 else 1  # odd charge at vertex zero

    def moment(mask):
        residual, shore = gauge(mask)
        return 0 if residual else sign(shore)

    blocks = defaultdict(list)
    for deg in range(3):
        for subset in combinations(range(m), deg):
            mask = sum(1 << j for j in subset)
            key, shore = gauge(mask)
            blocks[key].append((mask, shore))
    entries = 0
    # Within a coset all moment entries factor, including those involving root.
    for block in blocks.values():
        anchor = block[0][1]
        for i, (_, a) in enumerate(block):
            for _, b in block[i:]:
                assert sign(a ^ b) == sign(a ^ anchor) * sign(b ^ anchor)
                entries += 1
    checks = 0
    for v in range(n):
        star = sum(1 << j for j, _ in adj[v])
        near_cuts = [star]
        near_cuts.extend(star ^ sum(1 << e for e, _ in adj[u]) for u in range(n))
        for mask in near_cuts + [sum(1 << j for j in rng.sample(range(m), 2)) for _ in range(30)]:
            assert moment(mask ^ star) == moment(mask) * (-1 if v == 0 else 1)
            checks += 1
    return len(blocks), entries, checks


if __name__ == "__main__":
    print("physical face fibers (queries, total raw rows)", fibers())
    print("pseudo-moment (blocks, signed block entries, charged shifts)", pseudo_check(Random(6182)))
