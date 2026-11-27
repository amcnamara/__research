"""Controls for source-aware disjoint and odd-coverage learning."""
from itertools import product
from random import Random
from fixed_width_sign_inverse import accepted, maximal_cubes
from cube_cover_synthesis import separator, tree_value


def features_solution(terms, n, target=1):
    terms = [()] * target + terms
    base = [((1 << len(terms)) - 1, ())]
    for j in range(n):
        masks = [sum(int(all(i != j or x == b for i, x in t)) << k for k, t in enumerate(terms))
                 for b in (0, 1)]
        piv = {}
        base_next = []
        for vector, pre in base:
            for b, mask in enumerate(masks):
                orig = vector & mask
                v = orig
                while v and v.bit_length() in piv:
                    v ^= piv[v.bit_length()]
                if v:
                    piv[v.bit_length()] = v
                    base_next.append((orig, pre + (b,)))
        base = base_next
    return next((w for v, w in base if v.bit_count() % 2), None)


def leaves(tree, assignments=()):
    if isinstance(tree, int):
        return [assignments] if tree else []
    positions, children = tree
    return [leaf for bits, child in children.items()
            for leaf in leaves(child, assignments + tuple(zip(positions, bits)))]


def first_search(cnf, n):
    regs = [cnf[:i] + [((v, 1-b),) for v, b in c] for i, c in enumerate(cnf)]
    all_cubes = [maximal_cubes(g, n) for g in regs]
    seen = [set() for _ in regs]
    while True:
        tables = []
        for g, catalog, saved in zip(regs, all_cubes, seen):
            # Radius zero is enough to exercise the loop and its soundness.
            terms = [tuple((i, v) for i, v in enumerate(c) if v != -1) for c in catalog if c in saved]
            tables.append(separator(terms, g))
        cubes = [t for tree in tables for t in leaves(tree)]
        witness = features_solution(cubes, n)
        if witness is None:
            assert sum(1 << (n - len(t)) for t in cubes) == 1 << n
            assert all(any(all((v, 1-b) in leaf for v, b in clause) for clause in cnf) for leaf in cubes)
            return 0, sum(map(len, seen))
        if accepted(cnf, witness):
            return 1, sum(map(len, seen))
        j = next(i for i, g in enumerate(regs) if accepted(g, witness))
        assert not tree_value(tables[j], witness)[0]
        c = next(c for c in all_cubes[j] if all(z == -1 or z == b for z, b in zip(c, witness)))
        assert c not in seen[j]
        seen[j].add(c)


def test():
    rng = Random(331002)
    decisions = [0, 0]
    adds = 0
    for _ in range(105):
        n = 4
        cnf = [tuple((v, rng.randrange(2)) for v in rng.sample(range(n), rng.randrange(1, 4)))
               for _ in range(rng.randrange(3, 10))]
        out, steps = first_search(cnf, n)
        assert out == any(accepted(cnf, w) for w in product((0, 1), repeat=n))
        decisions[out] += 1
        adds += steps
    parity_tests = 0
    for n in range(3, 9):
        for charges in product(range(2), repeat=n):
            if not sum(charges) % 2:
                continue
            terms = [((j, a), ((j+1) % n, b)) for j, q in enumerate(charges)
                     for a, b in product((0, 1), repeat=2) if a ^ b != q]
            assert features_solution(terms, n) is None
            lost = terms.pop(rng.randrange(len(terms)))
            w = features_solution(terms, n)
            assert w is not None and all(w[j] == b for j, b in lost)
            parity_tests += 1
    return decisions, adds, parity_tests


if __name__ == '__main__':
    print('clause searches (negative, positive), new cubes, odd identities', test())
