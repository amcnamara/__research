"""Optional comparison with the November 28 public three-port tables.

Supply verify.py from kolinhuang0427/open-math-results at 4b2f97a9d,
targets/docker-2611.31145-cubic-3con-3dm-girth. Read only two literal
permutation tables. Never import or execute the external verifier.
"""
import ast
import hashlib
import sys
from pathlib import Path

from reading_three_girth_ports_from_the_signed_rare_rows import check


def tables(path):
    raw = Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="30325fa377ada90b18c541797b4d2158f2adae047b949d2bbf07e18e140a92b2"
    out = {t.targets[0].id:ast.literal_eval(t.value) for t in ast.parse(raw).body
           if isinstance(t,ast.Assign) and isinstance(t.targets[0],ast.Name)
           and t.targets[0].id in ('LEQ4_DATA','LEQ5_DATA')}
    return out["LEQ4_DATA"],out["LEQ5_DATA"]


def cap(data):
    # PROOF sections 2 and 3. Use tuples as variable names until the last step.
    L = data['L']
    rows = [[],[],[]]
    def arc(side,c,k):
        u = (c+1)%3
        v = (c+2)%3
        return (side,u,k),(side,v,(k+int(v==0))%L)

    for c in range(3):
        for i in range(L):
            rows[c].append((('f',i),('d',c,data['pf'][c][i]),('e',c,data['pe'][c][i])))
            z = ('z',c,i)
            d,e = (c+1)%3,(c+2)%3
            rows[d].append((*arc('d',d,i),z))
            rows[e].append((*arc('e',e,data['pz'][c][i]),z))
            rows[c].append((z,('off',c,2*i),('off',c,2*i+1)))
        available = [('off',t,k) for k in range(2*L) for t in range(3) if t!=c]
        for b,w in enumerate(data['sig'][c]):
            rows[c].append((('a',data['M'][c][b]),('b',b),available[w]))

    idx = {v:i for i,v in enumerate(sorted({v for layer in rows for row in layer for v in row}))}
    assert len(idx)==24*L+1
    ports = [idx['a',x[-1]] for x in data['M']]
    layers = [[tuple(idx[v] for v in row) for row in layer] for layer in rows]
    return len(idx),ports,layers


def bases():
    # A Latin square. For the 12-variable negative use row indices
    # of the actual three partitions in the receipt, not a nine-site twist.
    yield [(x,y,(x+y)%3) for x in range(3) for y in range(3)],3
    a = (0,1,2,0,1,3,0,2,3,1,2,3)
    b = (0,1,2,3,0,2,1,0,3,2,3,1)
    yield [(i//3,a[i],b[i]) for i in range(12)],0


if __name__=="__main__":
    for D in tables(sys.argv[1]):
        for T,count in bases():
            for seed in (37,38):
                check(2*D['r'],T,*cap(D),seed,count)
