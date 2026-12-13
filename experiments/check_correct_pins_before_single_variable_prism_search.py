"""Price a surviving connected component after correct old pins and unit propagation."""
from check_few_assignments_of_a_binary_prism_component import (
    budget, closure, components, excess, specimen)


def covered(k):
    n,rows,s,ports = specimen(k,False)
    m = 3*k+2
    assignment = dict.fromkeys(s,0)
    assignment[s[-1]] = 1
    local = {9*j+i+1:j for j in range(m) for i in range(9)}
    assignment.update((x,int((x-1)%9<3)) for x in local)
    for (i,j),(x,u,v) in ports.items():
        local[u] = local[v] = j
        assignment[u] = assignment[v] = assignment[x] if not assignment[s[i]] else 0
    assert len(assignment)==n
    assert all(any(assignment[abs(z)]==(z>0) for z in c) for c in rows)
    # Give three correct guesses, including an input on a copied triangle.
    given = [s[2],9*5+1,ports[9,8][1]]
    t = len(given)
    assert 20*t<=k
    outside = [m-1,m-2,5,8]
    free = {s[0],s[k],s[-1],s[5],s[8]}|{x for x,j in local.items() if j in outside}
    # Check after actual pins and again after generously fixing every
    # unprotected input on this satisfying path.
    e = excess(rows)
    lower = (3*k-1-t)*3
    cold = lower*(2*k+6-t)
    hot = lower*(k+8-t)
    assert 10*cold>=9*e and 20*hot>=9*e
    assert budget(cold)+budget(hot)>budget(e)
    for exposed in (set(given),set(given)|free):
        residual = closure(rows,{x:assignment[x] for x in exposed})
        x,u,v = ports[6,9]
        for site in (s[4],s[k+1],x,u,v):
            assert site not in exposed
            halves = []
            for b in (0,1):
                after = closure(residual,{site:b})
                assert after is not None
                halves.append(max(excess(c) for c in components(after)))
            assert halves[0]>=cold and halves[1]>=hot
            assert sum(map(budget,halves))>budget(e)
            print("width, actual exposure, full excess, tested name, largest surviving excesses",
                  k,len(exposed),e,site,halves,flush=True)
    return n


if __name__=="__main__":
    print("primary bits",covered(64))
