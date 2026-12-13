"""Find candidate integer supports using only anonymous diagonal truth tables.

One or both of the proposals can be empty or wrong on arbitrary inputs.
Only the independent signed projection and interval tests can exclude a bit.
"""

from collections import defaultdict
from dataclasses import dataclass


@dataclass(frozen=True)
class Supports:
    # Each item contains the two lists of equal positive events, in either order.
    isolated: tuple
    repeated: tuple

    def choices(self):
        """Pick a single numbered label per complementary class."""
        return tuple(tuple(a[0] for a,b in group)
                     for group in (self.isolated,self.repeated) if group)


def from_pairs(pairs):
    """Stream (i,j,mask), with bit 2*a+b meaning that (a,b) survives.

    A sublist or relaxed masks may produce different proposals. The proposals
    never certify a negative answer without testing all actual equations.
    """
    edges = defaultdict(list)
    implies = set()
    for i,j,mask in pairs:
        if i<0 or j<0 or i==j or not 0<mask<16:
            raise ValueError("expected two distinct numbered labels and a truth table")
        if mask in (9,11):
            implies.add(i)
        if mask in (9,13):
            implies.add(j)
        if mask in (6,9):
            edges[i].append((j,int(mask==6)))
            edges[j].append((i,int(mask==6)))
    visited = {}
    isolated, repeated = [],[]
    for i in sorted(edges):
        if i in visited:
            continue
        stack = [i]
        visited[i] = 0
        cls = ([],[])
        while stack:
            v = stack.pop()
            cls[visited[v]].append(v)
            for w,s in edges[v]:
                b = visited[v]^s
                if w not in visited:
                    visited[w] = b
                    stack.append(w)
                elif visited[w]!=b:
                    return Supports((),())
        if min(map(len,cls))>=16:
            repeated.append(tuple(tuple(sorted(a)) for a in cls))
        if all(len(a)==1 and a[0] not in implies for a in cls):
            isolated.append(tuple(tuple(a) for a in cls))
    return Supports(tuple(isolated),tuple(repeated))


def table_pairs(tables):
    for scope,good in tables.items():
        if len(scope)==2:
            mask = 0
            for a,b in good:
                mask |= 1<<(2*a+b)
            yield scope[0],scope[1],mask


def candidates(tables):
    """Supports for shared_integer_from_numbered_cubic_tables.trial."""
    return () if tables is None else from_pairs(table_pairs(tables)).choices()


def read_projection(tensor,marker,stats):
    """Given the checked layout, use the same pin, field and real tests on both bits."""
    from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests
    from shared_integer_from_numbered_cubic_tables import trial
    length = max(map(max,tensor))+1
    live = []
    for b in range(2):
        data = pin_tests(tensor,marker,b)
        choices = candidates(data)
        stats[b] = {"proposals": choices}
        if trial(data,length,stats[b],candidates=choices):
            live.append(b)
    return live[0] if len(live)==1 else None


def read(m,s,p,t,stats):
    """Try each validated physical layout on the matrix, syndrome, mark and budget."""
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout,(tensor,marker) in layouts(m,s,p,t):
        log = stats[layout] = {}
        value = read_projection(tensor,marker,log)
        if value is not None:
            return value
    return None
