"""Public near-perfect matching, independently optional arcs, and two named outputs."""

from collections import deque

from joint_certificates_on_fixed_bipartite_hosts import fixed_host_certificates


def arc_cell(n, u, v):
    if not (0 <= u < n and 1 <= v <= n and u != v):
        raise ValueError('expected an arc from a row to a different contracted column')
    return n*u+v-1


def path_host(n, arcs):
    """Pair the two names of each internal node. All cells outside the host are permitted."""
    if n < 1:
        raise ValueError('expected positive matching side')
    fixed = sum(1 << (n*i+i-1) for i in range(1,n))
    host = fixed
    for u,v in arcs:
        host |= 1 << arc_cell(n,u,v)
    return host,fixed


def ordered_arcs(n):
    return tuple((u,v) for u in range(n) for v in range(u+1,n+1))


def dense_arcs(n):
    return tuple((u,v) for u in range(n) for v in range(1,n+1) if u != v)


def joint_words(n, arcs, *, free_padding=False, falling_tag=False):
    host, fixed = path_host(n,arcs)
    return fixed_host_certificates(n,host,fixed_missing=fixed,free_padding=free_padding,
                                   falling_tag=falling_tag)


def read_both(n, optional, permission):
    """Ask a row-major permission callback and return (Hall tag, named incidence mask)."""
    neighbors = [set() for _ in range(n)]
    for u,v in optional:
        arc_cell(n,u,v)
        neighbors[u].add(v)
    parent = {0:None}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in sorted(neighbors[u]):
            if v in parent or permission(arc_cell(n,u,v)):
                continue
            parent[v] = u
            if v == n:
                path = set()
                matching = 0
                while parent[v] is not None:
                    prev = parent[v]
                    matching |= 1 << arc_cell(n,prev,v)
                    path.add(prev)
                    v = prev
                matching |= sum(1 << (n*i+i-1) for i in range(1,n) if i not in path)
                return False, matching
            queue.append(v)
    rows = sum(1 << u for u in parent)
    cols = sum(1 << (n+v-1) for v in range(1,n+1) if v not in parent)
    return True, rows|cols
