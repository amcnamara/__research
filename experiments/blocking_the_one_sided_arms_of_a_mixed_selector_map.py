"""A public solution on the hard rank selection image without finding its basis."""
from random import Random

from affine_projections_before_selecting_hidden_parity_defaults import (
    corner_list, links, point, presentations, recover, values,
)


def constant_section(n,H):
    system = links(n,H)
    if system is None:
        return None
    fixed = sum(i for i,(left,right) in system.items() if not left or not right)
    word = sum(i for i,(left,right) in system.items() if not right)
    if all((word ^ corner) & scope & fixed for scope,corner in H):
        return fixed,word
    return None


def bypass(N,rows):
    for chart in presentations(recover(N,rows)):
        answer = constant_section(chart.chart.n,corner_list(chart))
        if answer is None:
            continue
        _,w = answer
        physical = chart.lift(w)
        assert not values(rows,point(N,physical))
        return physical
    return None


if __name__ == "__main__":
    from both_selector_signs_separately_dispensable_on_every_mixed_site import gadget
    from check_compatible_arms_before_lifting_the_old_word import hidden, masks, uncharged
    rng = Random(719413)
    total = 0
    for k in range(1,17):
        n,F,H,*_ = gadget([[1,-2],[2,3],[-1],[-3]]*k)
        for _ in range(16):
            xor = rng.getrandbits(n)
            shifted = [(s,(v^xor)&s) for s,v in H]
            rng.shuffle(shifted)
            fixed,w = constant_section(n,shifted)
            assert (w^xor) & fixed == 0
            assert all(((v^xor) & s & fixed) for s,v in shifted)
            total += 1
    print("symbols",total,n,len(H))
    n,F,H = uncharged(1)
    N,rows,names = hidden(n,masks(n,F),83143)
    x = bypass(N,rows)
    assert x is not None
    old = values(names[3:3+n],2*x+1)
    assert all(old & m != v for m,v in F)
    print("no compatible basis",N,len(rows),"verified",old)
