"""Force selection of one active product per scope group, up to the link rows.

A literal is a signed nonzero integer. Site indices in the internal triples
are singleton masks. The first plane is unused. The all-zero word solves
the measured equations for every formula.
"""
from collections import defaultdict
from itertools import product
from affine_projections_before_selecting_hidden_parity_defaults import parts
from check_horn_deletions_that_change_under_identical_mixed_rows import close
from check_signed_selector_search_at_the_hidden_horn_budget import pair
from compatible_selector_arms_on_hidden_cubic_maps import Omission
from safe_substitutions_before_guessing_hidden_parity_sites import unavoidable


def gadget(clauses):
    # Guard D is deleted. v0,v1 are the two deleted layer sites.
    D = 4
    sites = 5
    nextbit = 1 << sites
    groups = []
    names = defaultdict(list)
    labels = {}
    z = 0

    def copy(literal):
        nonlocal sites,nextbit,z
        even,odd = nextbit,nextbit<<1
        nextbit <<= 2
        sites += 2
        j = abs(literal)
        names[j].extend((even,odd))
        labels[even] = (j,0)
        labels[odd] = (j,1)
        # Orient with the bypass bit true and the input bits false.
        z |= odd if j == bypass else even
        return odd if literal < 0 else even

    bypass = 1+max((abs(x) for C in clauses for x in C),default=0)
    for C in clauses:
        assert all(C)
        groups.append((0,[copy(x) for x in (*C,bypass)],None))
    for sign in [0,1]:
        groups.append((0,[copy(-bypass)],sign))
    for cycle in names.values():
        for h,x in enumerate(cycle):
            groups.append((1-(h&1),[x,cycle[(h+1)%len(cycle)]],None))

    laws = set()
    for sign,X,guard in groups:
        d = guard or 0
        u,v = nextbit, 8 << (d^sign)
        nextbit <<= 1
        sites += 1
        if guard is not None:
            laws.add((D,1-d,u,v,0))
        for i in X:
            laws.update(((i,1-sign,u,v,0),(u,1,D,i,d^sign),(v,1,D,i,d^sign)))
    F,H = [],[]
    for i,b,u,v,p in sorted(laws):
        for m,w in pair(i,b,u,v,p):
            H.append((m,w))
            if (m & ~28 & ~(z^w)).bit_count() <= 1:
                F.append((m,w))
    return sites,F,H,groups,labels,bypass


def check(clauses, exact=True):
    n,F,H,groups,labels,bypass = gadget(clauses)
    assert all(v for m,v in H)
    task = Omission(n,H)
    assert len(task.choices) == len(labels)+1 and set(task.choices)==set(labels)|{4}
    assert all(sorted(map(len,arms)) in [[1,1],[1,2]] for arms in task.system.values()
               if all(arms))
    assert all((c&28).bit_count() <= 1 for c in parts(task.system))
    assert all(len(x)==2 for x in task.choices.values()) and not unavoidable(n,task.system)
    assert task.rank == len(groups)+sum(sum(map(len,arms)) for arms in task.system.values()
                                          if not all(arms))
    if exact:
        assert close(n,F)[0] == set(H)
    # One charge at D suffices even for unsatisfiable input.
    off = {i: (j!=bypass)^b for i,(j,b) in labels.items()}
    assert task.independent(off.items())
    count = 0
    for word in product([0,1],repeat=bypass-1):
        truth = (0,)+word+(0,)
        answer = all(any(truth[abs(l)]^(l<0) for l in C) for C in clauses)
        count += answer
        for d in [0,1]:
            vote = {i:1^truth[j]^b for i,(j,b) in labels.items()}
            vote[4] = 1-d
            assert task.independent(vote.items()) == answer
    if len(task.choices) <= 14:
        optimum = task.best()
        assert len(task.choices)-len(optimum)==int(not count)
        if count:
            assert task.complete(optimum,0,{})[0]=="YES"
        full = sum(task.independent(zip(task.choices,bits))
                   for bits in product([0,1],repeat=len(task.choices)))
        assert full==2*count
    print("guarded",len(clauses),n,len(F),len(H),task.rank,len(task.branch),
          "input models",count,"closure",exact)


if __name__ == "__main__":
    for rows in [[[1]], [[1],[1]], [[1],[-1]], [[1,-2],[2]],
                 [[1,2,3],[-3,2,1]]]:
        check(rows)
    for last in [False,True]:
        cube = [[i+1 if ((s>>i)&1) else -(i+1) for i in range(3)]
                for s in range(7+int(last))]
        check(cube,False)
