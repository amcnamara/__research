"""Find disjoint nontrivial linear returns, or a certifiably consistent selector defect set."""

from collections import deque
from fractions import Fraction as F
from itertools import product

from visible_residue_selector_patterns import move


IDENTITY = (1,0,0,1)
PORTS = tuple(product(range(2),range(2),(1,-1)))


def linear_step(matrix, axis, sign):
    a,b,c,d = matrix
    if axis:
        return a,b,c+2*sign*a,d+2*sign*b
    return a+2*sign*c,b+2*sign*d,c,d


def edges(site, side):
    for axis,off,sign in PORTS:
        v = move(site,axis,off,sign,side)
        if site != v:
            yield site,v,axis,off,sign


def inverse(edge):
    u,v,a,o,s = edge
    return v,u,a,o,-s


def tree_path(parent, v):
    path = []
    while parent[v] is not None:
        edge = parent[v]
        path.append(edge)
        v = edge[0]
    return list(reversed(path))


def component_return(allowed, root, side):
    """BFS tree with group labels and a simple conflicting fundamental cycle if one exists."""
    pending = deque([root])
    label = {root: IDENTITY}
    parent = {root: None}
    while pending:
        u = pending.popleft()
        for edge in edges(u,side):
            _,v,axis,_,sign = edge
            if v not in allowed:
                continue
            value = linear_step(label[u],axis,sign)
            if v not in label:
                label[v],parent[v] = value,edge
                pending.append(v)
            elif label[v] != value:
                first,second = tree_path(parent,u),tree_path(parent,v)
                i = 0
                while i < min(len(first),len(second)) and first[i] == second[i]:
                    i += 1
                return first[i:]+[edge]+[inverse(e) for e in reversed(second[i:])], set(label)
    return [],set(label)


def consistently_lifts(sites, side):
    remaining = set(sites)
    while remaining:
        cycle, part = component_return(remaining,min(remaining),side)
        if cycle:
            return False
        remaining.difference_update(part)
    return True


def short_return_or_separator(sites, side, epsilon, find_return=component_return):
    """Partition into logarithmic-radius balls after removing at most epsilon*len(sites) vertices."""
    remaining, separator = set(sites),set()
    while remaining:
        root = min(remaining)
        ball, layer = {root},{root}
        while True:
            shell = {v for u in layer for _,v,_,_,_ in edges(u,side)
                     if v in remaining and v not in ball}
            if len(shell) <= epsilon*len(ball):
                break
            ball.update(shell)
            layer = shell
        cycle,_ = find_return(ball,root,side)
        if cycle:
            return cycle,set()
        separator.update(shell)
        remaining.difference_update(ball | shell)
    return [],separator


def pack_or_repair(sites, side, epsilon=F(1,400)):
    if not (0 < epsilon < 1 and side >= 1):
        raise ValueError("positive torus side and separator fraction in (0,1) required")
    remaining,cycles = set(sites),[]
    while remaining:
        cycle,separator = short_return_or_separator(remaining,side,epsilon)
        if not cycle:
            return cycles,separator
        cycles.append(cycle)
        remaining.difference_update(edge[0] for edge in cycle)
    return cycles,set()
