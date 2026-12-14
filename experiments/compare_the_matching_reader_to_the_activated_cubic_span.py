"""Use the same received mixed rows on both sides. Grant the matching method."""
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden, mark
from recovering_the_activated_cubic_system_from_one_hidden_map import bounded_word,recover,bits
from matching_the_affine_syndromes_of_hidden_choice_blocks import solve

def monomials(N, row):
    m=set()
    if row&1:m.add(0)
    for i in bits((row>>1)&((1<<N)-1)):m.add(1<<i)
    for term in bits(row>>(N+1)):
        i,j=divmod(term,N)
        if i<j:m.add((1<<i)|(1<<j))
    return m

cases = [(3, set(), "outside", ("YES", 2706, 8)),
         (3, set(range(7)), "outside", ("YES", 594, 1)),
         (3, set(range(8)), "empty", ("NO", None, 0)),
         (4, mark(4, 0), "empty", ("NO", None, 8)),
         (4, mark(4, 8), "outside", ("YES", 7671986, 4))]


def compare(n, active, old_status, answer):
    N,F,v=hidden(n,active,473)
    old=solve(N,[monomials(N,f) for f in F])
    new = bounded_word(recover(N, F), 16)
    assert old[0] == old_status and new == answer
    print(n, len(active), old, new)


if __name__ == "__main__":
    for case in cases:
        compare(*case)
