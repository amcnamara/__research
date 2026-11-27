"""Test packing-status search and decision-tree separation over signed CNFs."""
from itertools import combinations, product
from random import Random
from fixed_width_sign_inverse import accepted, maximal_cubes


def satisfies_term(word, term):
    return all(word[i] == v for i, v in term)


def status_search(cnf, n, requests):
    chosen = list(requests.items())
    pin_vars = [i for i, status in chosen if status >= 0]
    families = [[c for c in cnf if (i, requests[i]) in c] for i in pin_vars]
    for witness_list in product(*families):
        scopes = sorted(set(requests) | {i for c in witness_list for i, _ in c})
        for guess in product((-1, 0, 1), repeat=len(scopes)):
            status = dict(zip(scopes, guess))
            if any(status[i] != v for i, v in chosen):
                continue
            if any(any(j != i and status[j] == val for j, val in c)
                   for i, c in zip(pin_vars, witness_list)):
                continue
            other = [i for i in range(n) if i not in status]
            for bits in product((0, 1), repeat=len(other)):
                full = status | dict(zip(other, bits))
                if all(any(full[i] == v for i, v in c) for c in cnf):
                    return True
    return False


def separator(terms, clauses):
    if not terms:
        return 0
    if not clauses or not terms[0]:
        return 1
    query = sorted(i for i, _ in terms[0])
    children = {}
    for bits in product((0, 1), repeat=len(query)):
        p = dict(zip(query, bits))
        restterms = [tuple((i, v) for i, v in term if i not in p) for term in terms
                     if all(i not in p or p[i] == v for i, v in term)]
        restclauses = [tuple((i, v) for i, v in c if i not in p) for c in clauses
                       if not any(i in p and p[i] == v for i, v in c)]
        children[bits] = separator(restterms, restclauses)
    return query, children


def tree_value(tree, w):
    if isinstance(tree, int):
        return tree, 0
    variables, children = tree
    out, depth = tree_value(children[tuple(w[i] for i in variables)], w)
    return out, depth + len(variables)


def test():
    rng = Random(317717)
    searches = tests = 0
    n = 5
    pool = [tuple(zip(indices, values)) for k in (1, 2, 3) for indices in combinations(range(n), k)
            for values in product((0, 1), repeat=k)]
    for _ in range(90):
        cnf = rng.sample(pool, rng.randrange(1, 10))
        cubes = maximal_cubes(cnf, n)
        for _ in range(10):
            req = {i: rng.choice((-1, 0, 1)) for i in rng.sample(range(n), 2)}
            assert status_search(cnf, n, req) == any(all(c[i] == v for i, v in req.items()) for c in cubes)
            searches += 1
        terms = [tuple((i, v) for i, v in enumerate(c) if v >= 0) for c in cubes if rng.randrange(3)]
        tree = separator(terms, cnf)
        for w in product((0, 1), repeat=n):
            val, dep = tree_value(tree, w)
            assert any(satisfies_term(w, term) for term in terms) <= val <= accepted(cnf, w)
            assert dep <= max((len(t) for t in terms), default=0) * max(map(len, cnf))
            tests += 1
    return searches, tests


if __name__ == '__main__':
    print('maximal cube status searches and signed separators', test())
